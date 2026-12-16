-- Prove2me | Definitions.hex_37.hex_fd.Def_OAIQ844VE217
-- name    : OAIQ844VE217
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:20:31.879347+00:00
-- url     : https://prove2.me/theorems/37fd1c9a-d4e0-52c2-90e5-3abdbd82e7e6
-- title:
--   Definitions bundle OAIQ844VE217 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 393 declarations of OpenAI's Lean: 206 definitions and 187 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1898`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1903`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1906`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1918`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1935`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1944`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1947`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1971`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1973`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1981`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1985`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1993`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2314` and 166 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE204` and `OAIQ844VE205` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE231` and `OAIQ844VE232`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_01.hex_de.Def_OAIQ844VE204
import Definitions.hex_92.hex_c5.Def_OAIQ844VE205

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec1702_3440_1_1898 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1903 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1906 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1907 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1918 :
    Nat :=
  ec1702_3440_1_1898 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1935 :
    Nat :=
  ec1702_3440_1_1907 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1944 :
    Nat :=
  ec1702_3440_1_1906 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1947 :
    Nat :=
  ec1702_3440_1_1903 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1971 :
    Nat :=
  Nat.mul (nat_lit 8589934592) ec1702_3440_1_1935

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1973 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1981 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_72

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1985 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1993 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1918

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2000 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_72

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2040 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2050 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2051 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2053 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2075 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1973

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2081 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11488083564568328951063872798718)) ec1702_3440_1_1993

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2101 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2109 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2111 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2126 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2127 :
    Nat :=
  Nat.mul (nat_lit 11) ec1702_3440_1_2053

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2131 :
    Nat :=
  ec1702_3440_1_139 ec1702_3440_1_2075

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2139 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2142 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2151 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2201 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2233 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_754

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2238 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2259 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2260 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_754

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2288 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_997

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2291 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_944

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2292 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_997

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2298 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_944

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2299 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2238

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2314 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_2259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2345 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1088

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2352 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1078

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2365 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1078

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2368 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1088

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2379 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1175

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2406 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2412 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2423 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1175

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2426 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2484 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2426

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2487 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2491 :
    Nat :=
  Nat.mul (nat_lit 10) ec1702_3440_1_2423

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2494 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2513 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1264

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2516 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1264

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2559 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1333

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2566 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1333

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2575 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2577 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2584 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_2566

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2612 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1408

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2628 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2638 :
    Nat :=
  Nat.mul (nat_lit 10) ec1702_3440_1_2559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2639 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2640 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1408

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2669 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2675 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2680 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1487

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2684 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1487

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2706 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1530

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2709 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1547

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2726 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1547

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2728 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1530

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2744 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_2728

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2751 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1599

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2753 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1594

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2766 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1599

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2772 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1594

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2795 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2796 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_2772

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2798 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1701

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2799 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1701

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2800 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2831 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2834 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1734

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2838 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2840 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2799

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2842 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1734

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2866 :
    Nat :=
  ec1702_3440_1_1898 ec1702_3440_1_1824

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2870 :
    Nat :=
  ec1702_3440_1_1906 ec1702_3440_1_1788

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2881 :
    Nat :=
  ec1702_3440_1_1903 ec1702_3440_1_1788

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2883 :
    Nat :=
  ec1702_3440_1_1907 ec1702_3440_1_1824

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2894 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_2883

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2999 :
    Nat :=
  Nat.add ec1702_3440_1_1971 ec1702_3440_1_1981

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3013 :
    Nat :=
  Nat.add ec1702_3440_1_2000 ec1702_3440_1_2051

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3029 :
    Nat :=
  ec1702_3440_1_66 ec1702_3440_1_2999

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3050 :
    Nat :=
  ec1702_3440_1_66 ec1702_3440_1_3013

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3082 :
    Nat :=
  Nat.add ec1702_3440_1_1985 ec1702_3440_1_2238

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3119 :
    Nat :=
  Nat.add ec1702_3440_1_2109 ec1702_3440_1_2151

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3123 :
    Nat :=
  ec1702_3440_1_139 ec1702_3440_1_3082

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3131 :
    Nat :=
  Nat.add ec1702_3440_1_2233 ec1702_3440_1_2126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3137 :
    Nat :=
  Nat.add ec1702_3440_1_2298 ec1702_3440_1_2050

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3154 :
    Nat :=
  ec1702_3440_1_15 ec1702_3440_1_3119

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3165 :
    Nat :=
  ec1702_3440_1_15 ec1702_3440_1_3131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3178 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_3137

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3181 :
    Nat :=
  Nat.add ec1702_3440_1_2127 ec1702_3440_1_2365

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3195 :
    Nat :=
  Nat.add ec1702_3440_1_2201 ec1702_3440_1_2299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3229 :
    Nat :=
  ec1702_3440_1_121 ec1702_3440_1_3181

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3232 :
    Nat :=
  Nat.add ec1702_3440_1_2040 ec1702_3440_1_2566

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3239 :
    Nat :=
  Nat.add ec1702_3440_1_2259 ec1702_3440_1_2345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3250 :
    Nat :=
  Nat.add ec1702_3440_1_2612 ec1702_3440_1_2051

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3257 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_3232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3259 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_3239

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3261 :
    Nat :=
  Nat.add ec1702_3440_1_2639 ec1702_3440_1_2111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3280 :
    Nat :=
  Nat.add ec1702_3440_1_2314 ec1702_3440_1_2484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3283 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3295 :
    Nat :=
  Nat.add ec1702_3440_1_2412 ec1702_3440_1_2406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3297 :
    Nat :=
  ec1702_3440_1_2584 ec1702_3440_1_2299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3302 :
    Nat :=
  ec1702_3440_1_125 ec1702_3440_1_3280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3313 :
    Nat :=
  Nat.add ec1702_3440_1_2379 ec1702_3440_1_2494

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3323 :
    Nat :=
  Nat.add ec1702_3440_1_2881 ec1702_3440_1_1947

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3332 :
    Nat :=
  Nat.add ec1702_3440_1_2894 ec1702_3440_1_1918

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3336 :
    Nat :=
  Nat.add ec1702_3440_1_2491 ec1702_3440_1_2494

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 110680464442257309695)) ec1702_3440_1_3336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3363 :
    Nat :=
  Nat.add ec1702_3440_1_2638 ec1702_3440_1_2513

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3365 :
    Nat :=
  Nat.add ec1702_3440_1_2796 ec1702_3440_1_2260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3370 :
    Nat :=
  Nat.add ec1702_3440_1_2798 ec1702_3440_1_2299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3383 :
    Nat :=
  Nat.add ec1702_3440_1_2795 ec1702_3440_1_2292

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3384 :
    Nat :=
  Nat.add ec1702_3440_1_2706 ec1702_3440_1_2379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3386 :
    Nat :=
  ec1702_3440_1_15 ec1702_3440_1_3365

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3389 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3363

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3392 :
    Nat :=
  Nat.add ec1702_3440_1_2575 ec1702_3440_1_2675

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3393 :
    Nat :=
  Nat.add ec1702_3440_1_2831 ec1702_3440_1_2299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3396 :
    Nat :=
  ec1702_3440_1_2584 ec1702_3440_1_2680

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3402 :
    Nat :=
  ec1702_3440_1_16 ec1702_3440_1_3383

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3407 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1069911156275153993727)) ec1702_3440_1_3384

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3418 :
    Nat :=
  Nat.add ec1702_3440_1_2487 ec1702_3440_1_2753

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3420 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3396

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3435 :
    Nat :=
  Nat.add ec1702_3440_1_2516 ec1702_3440_1_2798

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3440 :
    Nat :=
  Nat.add ec1702_3440_1_2709 ec1702_3440_1_2628

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3449 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 147573952589676412927)) ec1702_3440_1_3418

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3454 :
    Nat :=
  Nat.add ec1702_3440_1_2640 ec1702_3440_1_2744

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3465 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3468 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3440

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3475 :
    Nat :=
  Nat.add ec1702_3440_1_2684 ec1702_3440_1_2751

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3484 :
    Nat :=
  ec1702_3440_1_121 ec1702_3440_1_3454

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3511 :
    Nat :=
  Nat.add ec1702_3440_1_2669 ec1702_3440_1_2866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3525 :
    Nat :=
  Nat.add ec1702_3440_1_2840 ec1702_3440_1_2766

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3532 :
    Nat :=
  ec1702_3440_1_15 ec1702_3440_1_3511

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3536 :
    Nat :=
  Nat.add ec1702_3440_1_2800 ec1702_3440_1_2842

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3541 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3525

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3556 :
    Nat :=
  Nat.add ec1702_3440_1_2101 ec1702_3440_1_3195

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3571 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3556

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3574 :
    Nat :=
  Nat.add ec1702_3440_1_1944 ec1702_3440_1_3297

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3584 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3574

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3603 :
    Nat :=
  Nat.add ec1702_3440_1_3302 ec1702_3440_1_2131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3604 :
    Nat :=
  Nat.add ec1702_3440_1_2352 ec1702_3440_1_3250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3609 :
    Nat :=
  Nat.add ec1702_3440_1_3332 ec1702_3440_1_2081

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3623 :
    Nat :=
  ec1702_3440_1_121 ec1702_3440_1_3604

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3627 :
    Nat :=
  Nat.add ec1702_3440_1_3295 ec1702_3440_1_2291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3632 :
    Nat :=
  Nat.add ec1702_3440_1_2288 ec1702_3440_1_3313

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3636 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_3627

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3647 :
    Nat :=
  ec1702_3440_1_16 ec1702_3440_1_3632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3658 :
    Nat :=
  Nat.add ec1702_3440_1_2142 ec1702_3440_1_3393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3659 :
    Nat :=
  Nat.add ec1702_3440_1_2139 ec1702_3440_1_3392

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3669 :
    Nat :=
  ec1702_3440_1_15 ec1702_3440_1_3659

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3673 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3658

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3712 :
    Nat :=
  Nat.add ec1702_3440_1_2838 ec1702_3440_1_3323

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3714 :
    Nat :=
  Nat.add ec1702_3440_1_3050 ec1702_3440_1_3154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3719 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3712

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3721 :
    Nat :=
  Nat.add ec1702_3440_1_3029 ec1702_3440_1_3229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3741 :
    Nat :=
  Nat.add ec1702_3440_1_2870 ec1702_3440_1_3370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3748 :
    Nat :=
  Nat.add ec1702_3440_1_3475 ec1702_3440_1_2726

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3749 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3741

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3758 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3748

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3761 :
    Nat :=
  Nat.add ec1702_3440_1_2577 ec1702_3440_1_3536

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3773 :
    Nat :=
  ec1702_3440_1_16 ec1702_3440_1_3761

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3795 :
    Nat :=
  Nat.add ec1702_3440_1_3259 ec1702_3440_1_3257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3806 :
    Nat :=
  Nat.add ec1702_3440_1_3123 ec1702_3440_1_3389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3826 :
    Nat :=
  Nat.add ec1702_3440_1_3165 ec1702_3440_1_3402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3889 :
    Nat :=
  Nat.add ec1702_3440_1_3407 ec1702_3440_1_3449

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3892 :
    Nat :=
  Nat.add ec1702_3440_1_3386 ec1702_3440_1_3484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3918 :
    Nat :=
  Nat.add ec1702_3440_1_3178 ec1702_3440_1_3636

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3925 :
    Nat :=
  Nat.add ec1702_3440_1_3420 ec1702_3440_1_3541

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3997 :
    Nat :=
  Nat.add ec1702_3440_1_3283 ec1702_3440_1_3749

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4013 :
    Nat :=
  Nat.add ec1702_3440_1_3571 ec1702_3440_1_3673

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4023 :
    Nat :=
  Nat.add ec1702_3440_1_3647 ec1702_3440_1_3623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4048 :
    Nat :=
  Nat.add ec1702_3440_1_3609 ec1702_3440_1_3714

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4091 :
    Nat :=
  Nat.add ec1702_3440_1_3532 ec1702_3440_1_3826

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4102 :
    Nat :=
  Nat.add ec1702_3440_1_3355 ec1702_3440_1_3892

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4106 :
    Nat :=
  Nat.add ec1702_3440_1_3603 ec1702_3440_1_3806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4108 :
    Nat :=
  Nat.add ec1702_3440_1_3669 ec1702_3440_1_3773

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4112 :
    Nat :=
  Nat.add ec1702_3440_1_3719 ec1702_3440_1_3758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4115 :
    Nat :=
  Nat.add ec1702_3440_1_3468 ec1702_3440_1_3918

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4204 :
    Nat :=
  Nat.add ec1702_3440_1_3584 ec1702_3440_1_4013

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4242 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4241 I A ec_h0 C n H u) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4241 I A ec_h0 C n H u) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_91 (ec1702_3440_1_4241 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4256 :
    Nat :=
  Nat.add ec1702_3440_1_3465 ec1702_3440_1_4112

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4263 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3667 n) ec1702_3440_1_214 (ec1702_3440_1_3016 n) :=
  fun (n : Real) ↦ ec1702_3440_1_3702 n ec1702_3440_1_214 (ec1702_3440_1_2959 n) (ec1702_3440_1_3016 n) (ec1702_3440_1_3700 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4289 :
    Nat :=
  Nat.add ec1702_3440_1_3721 ec1702_3440_1_4102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4309 :
    Nat :=
  Nat.add ec1702_3440_1_4023 ec1702_3440_1_3889

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4360 :
    Nat :=
  Nat.add ec1702_3440_1_3925 ec1702_3440_1_4115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4394 :
    Nat :=
  Nat.add ec1702_3440_1_3795 ec1702_3440_1_4256

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4396 :
    Nat :=
  Nat.add ec1702_3440_1_4108 ec1702_3440_1_4091

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4408 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_1799 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_166 n) (ec1702_3440_1_1429 I A C) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_1799 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_798 n (ec1702_3440_1_1429 I A C)) (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_2222 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_166 n) (ec1702_3440_1_1429 I A C) (ec1702_3440_1_1184 n) (ec1702_3440_1_1847 I A C) (ec1702_3440_1_2222 I A C n) (ec1702_3440_1_209 n) (ec1702_3440_1_1436 I A C) (ec1702_3440_1_1476 I A C (ec1702_3440_1_1184 n) ec1702_3440_1_306 (ec1702_3440_1_1184 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_1184 n)))) (ec1702_3440_1_1461 I A C (ec1702_3440_1_166 n) (ec1702_3440_1_1847 I A C) (ec1702_3440_1_1184 n) (ec1702_3440_1_2222 I A C n) (ec1702_3440_1_1436 I A C) (ec1702_3440_1_209 n) (ec1702_3440_1_1682 I A C (ec1702_3440_1_1184 n) (ec1702_3440_1_1184 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_1184 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1799 I A C n)) (ec1702_3440_1_645 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4410 :
    Nat :=
  Nat.add ec1702_3440_1_3997 ec1702_3440_1_4204

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4413 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3667 n) ec1702_3440_1_96 (ec1702_3440_1_1915 n) :=
  fun (n : Real) ↦ ec1702_3440_1_3702 n ec1702_3440_1_96 (ec1702_3440_1_2008 n) (ec1702_3440_1_1915 n) (ec1702_3440_1_4263 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4417 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_331 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2604 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec1702_3440_1_42 (ec1702_3440_1_2604 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2654 I A C (ec1702_3440_1_2604 I A C)) (ec1702_3440_1_2654 I A C (ec1702_3440_1_2604 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2654 I A C (ec1702_3440_1_2604 I A C)) (ec1702_3440_1_2654 I A C (ec1702_3440_1_2604 I A C))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2654 I A C (ec1702_3440_1_2215 I A C _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2604 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4418 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_362 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2597 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec1702_3440_1_42 (ec1702_3440_1_2597 I A C) (ec1702_3440_1_362 I A C) ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2657 I A C (ec1702_3440_1_2597 I A C)) (ec1702_3440_1_2657 I A C (ec1702_3440_1_2597 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2657 I A C (ec1702_3440_1_2597 I A C)) (ec1702_3440_1_2657 I A C (ec1702_3440_1_2597 I A C))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2657 I A C (ec1702_3440_1_2223 I A C _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2597 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4445 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2597 I A C) ec1702_3440_1_873)) (ec1702_3440_1_3552 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_2890 n (ec1702_3440_1_2597 I A C) ec1702_3440_1_873 (ec1702_3440_1_3364 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_4084 I A C n) (ec1702_3440_1_2885 n) (ec1702_3440_1_3568 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4447 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4020 I A C n) ec1702_3440_1_214 (ec1702_3440_1_3945 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4033 I A C n ec1702_3440_1_214 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3945 I A C n) (ec1702_3440_1_4039 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4458 :
    Nat :=
  Nat.add ec1702_3440_1_4106 ec1702_3440_1_4360

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4481 :
    Nat :=
  Nat.add ec1702_3440_1_4048 ec1702_3440_1_4396

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4496 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_1688 I A ec_h0 C H u) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3012 I A ec_h0 C H u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_42 (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_1688 I A ec_h0 C H u) ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_3024 I A ec_h0 C H u (ec1702_3440_1_3012 I A ec_h0 C H u)) (ec1702_3440_1_3024 I A ec_h0 C H u (ec1702_3440_1_3012 I A ec_h0 C H u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_3024 I A ec_h0 C H u (ec1702_3440_1_3012 I A ec_h0 C H u)) (ec1702_3440_1_3024 I A ec_h0 C H u (ec1702_3440_1_3012 I A ec_h0 C H u))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_3024 I A ec_h0 C H u (ec1702_3440_1_2853 I A ec_h0 C H u _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_3012 I A ec_h0 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4497 :
    Nat :=
  Nat.add ec1702_3440_1_4309 ec1702_3440_1_4289

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4500 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4501 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_54 n).2.1 (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4503 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_220) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_865 n).1 (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4505 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_331 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec1702_3440_1_331 I A C) (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_627 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4509 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1303 n).1 ((ec1702_3440_1_864 n).1 (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4511 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1224 I A C).1 (ec1702_3440_1_4505 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4514 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_331 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) (ec1702_3440_1_4503 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_508 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4517 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1240 I A C (ec1702_3440_1_4514 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4535 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1771 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1315 n) (ec1702_3440_1_1771 n) (ec1702_3440_1_4509 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_3564 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4562 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4565 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4570 :
    Nat :=
  Nat.add ec1702_3440_1_4394 ec1702_3440_1_4410

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4577 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4020 I A C n) ec1702_3440_1_96 (ec1702_3440_1_3633 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4033 I A C n ec1702_3440_1_96 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3633 I A C n) (ec1702_3440_1_4447 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4599 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) ec1702_3440_1_873) (ec1702_3440_1_3020 I A C)) (ec1702_3440_1_3552 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_3035 n (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3552 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_4445 I A C n) (ec1702_3440_1_3056 I A C) (ec1702_3440_1_3568 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4657 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1288 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_526 (ec1702_3440_1_2277 I A C) ec1702_3440_1_2617 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1288 I A C) (nat_lit 0) ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_2543 I A C)) (ec1702_3440_1_2552 I A C ec1702_3440_1_214 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1380 I A C) (ec1702_3440_1_2563 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_2582 I A C ec1702_3440_1_981 ec1702_3440_1_2154 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2543 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_331 I A C) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_2589 I A C) (ec1702_3440_1_2581 I A C ec1702_3440_1_96 (ec1702_3440_1_331 I A C) ec1702_3440_1_800 (ec1702_3440_1_3637 I A C)) (ec1702_3440_1_286 I A C)) (ec1702_3440_1_2582 I A C ec1702_3440_1_847 ec1702_3440_1_1826 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2543 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_2589 I A C) (ec1702_3440_1_2581 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3879 I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2543 I A C) (ec1702_3440_1_1023 I A C) (ec1702_3440_1_1288 I A C) ec1702_3440_1_1341 ec1702_3440_1_933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2543 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_306 ec1702_3440_1_683 ec1702_3440_1_546 (ec1702_3440_1_2552 I A C ec1702_3440_1_96 (ec1702_3440_1_331 I A C) ec1702_3440_1_800 (ec1702_3440_1_3637 I A C)) (ec1702_3440_1_2552 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3879 I A C))) (ec1702_3440_1_2581 I A C ec1702_3440_1_214 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1380 I A C) (ec1702_3440_1_2563 I A C)) (ec1702_3440_1_1033 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4658 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1644 I A C n).1 (ec1702_3440_1_4501 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4517 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4675 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1037 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_1886 n) ec1702_3440_1_2617 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1037 n) (nat_lit 0) ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_2204 n)) (ec1702_3440_1_2177 n ec1702_3440_1_214 (ec1702_3440_1_1037 n) (ec1702_3440_1_1190 n) (ec1702_3440_1_2198 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_2209 n ec1702_3440_1_981 ec1702_3440_1_2154 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2204 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_2214 n) (ec1702_3440_1_2173 n ec1702_3440_1_96 n ec1702_3440_1_800 (ec1702_3440_1_3461 n)) (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_2209 n ec1702_3440_1_847 ec1702_3440_1_1826 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2204 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_2214 n) (ec1702_3440_1_2173 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3735 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2204 n) (ec1702_3440_1_444 n) (ec1702_3440_1_1037 n) ec1702_3440_1_1341 ec1702_3440_1_933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2204 n) n ec1702_3440_1_306 ec1702_3440_1_683 ec1702_3440_1_546 (ec1702_3440_1_2177 n ec1702_3440_1_96 n ec1702_3440_1_800 (ec1702_3440_1_3461 n)) (ec1702_3440_1_2177 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3735 n))) (ec1702_3440_1_2173 n ec1702_3440_1_214 (ec1702_3440_1_1037 n) (ec1702_3440_1_1190 n) (ec1702_3440_1_2198 n)) (ec1702_3440_1_459 n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4721 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1037 n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1834 I A C n).1 (ec1702_3440_1_4657 I A C) (ec1702_3440_1_4675 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4725 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) (ec1702_3440_1_362 I A C) n) (ec1702_3440_1_3550 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_262 (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) n (ec1702_3440_1_2952 n) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_4418 I A C) (ec1702_3440_1_4399 n) (@ec1702_3440_1_255 (ec1702_3440_1_3020 I A C) (ec1702_3440_1_2952 n) (ec1702_3440_1_3151 n) (ec1702_3440_1_3550 I A C n) (@ec1702_3440_1_205 (ec1702_3440_1_2372 n) (ec1702_3440_1_2846 n) (@ec1702_3440_1_294 n ec1702_3440_1_880 ec1702_3440_1_866 (ec1702_3440_1_1225 n) ec1702_3440_1_867 (ec1702_3440_1_2846 n) (ec1702_3440_1_1293 n) ec1702_3440_1_3548 (@Eq.rec.{0, 1} Real (ec1702_3440_1_2846 n) (fun (x : Real) (h : ec1702_3440_1_2874 n x) ↦ @Eq.{1} Real (@ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_867 x) (ec1702_3440_1_2846 n)) (ec1702_3440_1_2476 n ec1702_3440_1_880 ec1702_3440_1_3521) (ec1702_3440_1_2846 n) (@Eq.symm.{1} Real (ec1702_3440_1_2846 n) (ec1702_3440_1_2846 n) (@Eq.mpr.{0} (ec1702_3440_1_2874 n (ec1702_3440_1_2846 n)) (ec1702_3440_1_2874 n (ec1702_3440_1_2846 n)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2874 n (ec1702_3440_1_2846 n)) (ec1702_3440_1_2874 n (ec1702_3440_1_2846 n))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2874 n (ec1702_3440_1_2554 n _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2846 n))))))) (@ec1702_3440_1_2905 I A C (ec1702_3440_1_3151 n) (ec1702_3440_1_3550 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3550 I A C n) (@ec1702_3440_1_2687 I A C (ec1702_3440_1_2846 n) ec1702_3440_1_873 (ec1702_3440_1_3362 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_3500 I A C (ec1702_3440_1_1225 n) ec1702_3440_1_880 (ec1702_3440_1_3745 I A C)) (ec1702_3440_1_2665 I A C) (ec1702_3440_1_3563 I A C n)) (ec1702_3440_1_104 (ec1702_3440_1_3151 n)) (ec1702_3440_1_3563 I A C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4728 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) H) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_262 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_3118 I A ec_h0 ec_h1 ec_h2 C u) H (ec1702_3440_1_2947 H) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_42 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2813 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2813 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2813 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2813 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2813 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2445 I A ec_h0 ec_h1 ec_h2 C u _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)))) (ec1702_3440_1_4400 H) (@ec1702_3440_1_255 (ec1702_3440_1_3118 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2947 H) (ec1702_3440_1_3147 H) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4630 H) (@ec1702_3440_1_39 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_873 (ec1702_3440_1_3147 H) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_69 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2824 H) ec1702_3440_1_873 (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_99 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_866 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1228 H) ec1702_3440_1_880 (ec1702_3440_1_1917 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 ec1702_3440_1_3517)) (ec1702_3440_1_28 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_3589 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_3184 H) (ec1702_3440_1_3589 I A ec_h0 ec_h1 ec_h2 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4729 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) H) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_262 (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_3112 I A ec_h0 ec_h1 ec_h2 C u) H (ec1702_3440_1_2947 H) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_42 (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2814 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2814 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2814 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2814 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2814 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2438 I A ec_h0 ec_h1 ec_h2 C u _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)))) (ec1702_3440_1_4400 H) (@ec1702_3440_1_255 (ec1702_3440_1_3112 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2947 H) (ec1702_3440_1_3147 H) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4630 H) (@ec1702_3440_1_39 (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_873 (ec1702_3440_1_3147 H) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_69 (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2824 H) ec1702_3440_1_873 (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_1072 (ec1702_3440_1_2824 H) (ec1702_3440_1_2824 H) (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 (ec1702_3440_1_1940 (ec1702_3440_1_1228 H) ec1702_3440_1_880 ec1702_3440_1_3517)) (ec1702_3440_1_28 (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_3588 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_3184 H) (ec1702_3440_1_3588 I A ec_h0 ec_h1 ec_h2 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4752 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_306 (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_3228 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec1702_3440_1_2229 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3021 I A C) (ec1702_3440_1_3228 I A C) ec1702_3440_1_1678 (@ec1702_3440_1_30 (ec1702_3440_1_331 I A C) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3021 I A C) ec1702_3440_1_198 (ec1702_3440_1_954 ec1702_3440_1_874 ec1702_3440_1_883) (ec1702_3440_1_4417 I A C) (@ec1702_3440_1_92 ec1702_3440_1_198 (nat_lit 20) (@ec1702_3440_1_62 ec1702_3440_1_198 (nat_lit 20) (@Eq.refl.{1} Nat ec1702_3440_1_198))) (@ec1702_3440_1_1 (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3021 I A C) ec1702_3440_1_1866 ec1702_3440_1_874 ec1702_3440_1_282 (ec1702_3440_1_3021 I A C) (@ec1702_3440_1_159 (ec1702_3440_1_2604 I A C) (ec1702_3440_1_2598 I A C) ec1702_3440_1_874 (@ec1702_3440_1_1941 ec1702_3440_1_874 ec1702_3440_1_874 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2598 I A C) (ec1702_3440_1_2598 I A C) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Nat (ec1702_3440_1_1452 ec1702_3440_1_874) (nat_lit 20) ec1702_3440_1_513 (@ec1702_3440_1_1624 ec1702_3440_1_874 (nat_lit 1) (nat_lit 20) (nat_lit 20) ec1702_3440_1_1186 ec1702_3440_1_885 (ec1702_3440_1_767 (nat_lit 20)) (@Eq.refl.{1} Nat (nat_lit 20)))) (ec1702_3440_1_1061 ec1702_3440_1_874 ec1702_3440_1_2014) (@Eq.mpr.{0} (ec1702_3440_1_2659 I A C (ec1702_3440_1_2598 I A C)) (ec1702_3440_1_2659 I A C (ec1702_3440_1_2598 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2659 I A C (ec1702_3440_1_2598 I A C)) (ec1702_3440_1_2659 I A C (ec1702_3440_1_2598 I A C))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2659 I A C (ec1702_3440_1_2211 I A C _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2598 I A C))) (ec1702_3440_1_3746 I A C))) (@ec1702_3440_1_154 (ec1702_3440_1_3019 I A C) ec1702_3440_1_866 ec1702_3440_1_1028) (@ec1702_3440_1_39 (ec1702_3440_1_2598 I A C) ec1702_3440_1_873 ec1702_3440_1_1866 (ec1702_3440_1_3021 I A C) ec1702_3440_1_873 (ec1702_3440_1_3021 I A C) (@ec1702_3440_1_69 (ec1702_3440_1_2598 I A C) ec1702_3440_1_866 ec1702_3440_1_873 (ec1702_3440_1_2598 I A C) ec1702_3440_1_873 (ec1702_3440_1_3021 I A C) (ec1702_3440_1_3746 I A C) (ec1702_3440_1_28 (ec1702_3440_1_2598 I A C)) (ec1702_3440_1_3057 I A C)) ec1702_3440_1_1962 (ec1702_3440_1_3057 I A C)))) (@ec1702_3440_1_2032 (ec1702_3440_1_3021 I A C) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3228 I A C) (@ec1702_3440_1_205 (ec1702_3440_1_2598 I A C) (ec1702_3440_1_2925 I A C) (@ec1702_3440_1_234 (ec1702_3440_1_331 I A C) ec1702_3440_1_874 ec1702_3440_1_866 (ec1702_3440_1_1433 I A C) ec1702_3440_1_867 (ec1702_3440_1_2925 I A C) (@Eq.refl.{1} Real (ec1702_3440_1_1433 I A C)) ec1702_3440_1_3548 (@Eq.rec.{0, 1} Real (ec1702_3440_1_2925 I A C) (fun (x : Real) (h : ec1702_3440_1_2946 I A C x) ↦ @Eq.{1} Real (@ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_867 x) (ec1702_3440_1_2925 I A C)) (ec1702_3440_1_1931 (ec1702_3440_1_1433 I A C) ec1702_3440_1_874 ec1702_3440_1_3521) (ec1702_3440_1_2925 I A C) (@Eq.symm.{1} Real (ec1702_3440_1_2925 I A C) (ec1702_3440_1_2925 I A C) (@Eq.mpr.{0} (ec1702_3440_1_2946 I A C (ec1702_3440_1_2925 I A C)) (ec1702_3440_1_2946 I A C (ec1702_3440_1_2925 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2946 I A C (ec1702_3440_1_2925 I A C)) (ec1702_3440_1_2946 I A C (ec1702_3440_1_2925 I A C))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2946 I A C (ec1702_3440_1_2724 I A C _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2925 I A C))))))) (@ec1702_3440_1_1557 (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3228 I A C) ec1702_3440_1_873 (ec1702_3440_1_3228 I A C) (@ec1702_3440_1_1118 (ec1702_3440_1_2925 I A C) ec1702_3440_1_873 (ec1702_3440_1_2925 I A C) ec1702_3440_1_873 (ec1702_3440_1_3228 I A C) (ec1702_3440_1_1940 (ec1702_3440_1_1433 I A C) ec1702_3440_1_874 ec1702_3440_1_3517) ec1702_3440_1_1090 (ec1702_3440_1_3249 I A C)) (ec1702_3440_1_104 (ec1702_3440_1_3228 I A C)) (ec1702_3440_1_3249 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4771 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1037 n)) (ec1702_3440_1_3957 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_65 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_3286 I A C) (ec1702_3440_1_1037 n) (ec1702_3440_1_3246 n) (ec1702_3440_1_3957 I A C n) (@ec1702_3440_1_123 (ec1702_3440_1_331 I A C) (ec1702_3440_1_3019 I A C) ec1702_3440_1_306 ec1702_3440_1_1866 (ec1702_3440_1_3286 I A C) (ec1702_3440_1_4417 I A C) ec1702_3440_1_1678 (ec1702_3440_1_3711 I A C ec1702_3440_1_866 (ec1702_3440_1_3053 I A C))) (@ec1702_3440_1_123 n (ec1702_3440_1_2952 n) ec1702_3440_1_306 ec1702_3440_1_1866 (ec1702_3440_1_3246 n) (ec1702_3440_1_4399 n) ec1702_3440_1_1678 (@ec1702_3440_1_91 (ec1702_3440_1_2952 n) ec1702_3440_1_873 (ec1702_3440_1_2952 n) ec1702_3440_1_866 (ec1702_3440_1_2967 n))) (@ec1702_3440_1_1131 (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3246 n) (ec1702_3440_1_3246 n) (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_3957 I A C n) (@ec1702_3440_1_1118 ec1702_3440_1_866 (ec1702_3440_1_2952 n) ec1702_3440_1_866 (ec1702_3440_1_2952 n) (ec1702_3440_1_3246 n) ec1702_3440_1_3517 (@ec1702_3440_1_1118 (ec1702_3440_1_2372 n) ec1702_3440_1_873 (ec1702_3440_1_2372 n) ec1702_3440_1_873 (ec1702_3440_1_2952 n) (ec1702_3440_1_1940 n ec1702_3440_1_880 ec1702_3440_1_3517) ec1702_3440_1_1090 (ec1702_3440_1_2967 n)) (ec1702_3440_1_3663 n ec1702_3440_1_866 (ec1702_3440_1_2975 n))) (@ec1702_3440_1_39 (ec1702_3440_1_2604 I A C) ec1702_3440_1_873 (ec1702_3440_1_3246 n) (ec1702_3440_1_3756 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3756 I A C n) (@ec1702_3440_1_2679 I A C ec1702_3440_1_866 (ec1702_3440_1_2952 n) (ec1702_3440_1_2604 I A C) (ec1702_3440_1_3437 I A C n) (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_3743 I A C) (@ec1702_3440_1_2679 I A C (ec1702_3440_1_2372 n) ec1702_3440_1_873 (ec1702_3440_1_3226 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3437 I A C n) (@ec1702_3440_1_99 (ec1702_3440_1_2604 I A C) ec1702_3440_1_866 (ec1702_3440_1_2604 I A C) n ec1702_3440_1_880 (ec1702_3440_1_3743 I A C)) (ec1702_3440_1_28 (ec1702_3440_1_2604 I A C)) (ec1702_3440_1_7 (ec1702_3440_1_3437 I A C n))) (ec1702_3440_1_3711 I A C (ec1702_3440_1_3226 I A C n) (ec1702_3440_1_3053 I A C))) (ec1702_3440_1_104 (ec1702_3440_1_3246 n)) (ec1702_3440_1_7 (ec1702_3440_1_3756 I A C n))) (@ec1702_3440_1_79 (ec1702_3440_1_2952 n) (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_3922 I A C n) ec1702_3440_1_866 (@ec1702_3440_1_1101 (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_2372 n) (ec1702_3440_1_70 (ec1702_3440_1_3756 I A C n)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4789 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2959 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_3667 n) ec1702_3440_1_2633 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2959 n) (nat_lit 0) ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3699 n)) (ec1702_3440_1_3697 n ec1702_3440_1_214 (ec1702_3440_1_2959 n) (ec1702_3440_1_3016 n) (ec1702_3440_1_3700 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_3703 n ec1702_3440_1_847 ec1702_3440_1_2242 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3699 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1771 n) (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_3704 n) (ec1702_3440_1_3701 n (nat_lit 1) (ec1702_3440_1_1771 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4413 n)) (ec1702_3440_1_4535 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_3703 n ec1702_3440_1_981 ec1702_3440_1_1816 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3699 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2008 n) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_3704 n) (ec1702_3440_1_3701 n ec1702_3440_1_96 (ec1702_3440_1_2008 n) (ec1702_3440_1_1915 n) (ec1702_3440_1_4263 n)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_1722 n) n).2.2.2.2.1 (ec1702_3440_1_3860 n) (ec1702_3440_1_4500 I A ec_h0 ec_h2 C n H h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3699 n) (ec1702_3440_1_2919 n) (ec1702_3440_1_2959 n) ec1702_3440_1_1312 ec1702_3440_1_933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3699 n) (ec1702_3440_1_1771 n) (ec1702_3440_1_2008 n) ec1702_3440_1_546 ec1702_3440_1_683 (ec1702_3440_1_3697 n (nat_lit 1) (ec1702_3440_1_1771 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4413 n)) (ec1702_3440_1_3697 n ec1702_3440_1_96 (ec1702_3440_1_2008 n) (ec1702_3440_1_1915 n) (ec1702_3440_1_4263 n))) (ec1702_3440_1_3701 n ec1702_3440_1_214 (ec1702_3440_1_2959 n) (ec1702_3440_1_3016 n) (ec1702_3440_1_3700 n)) (ec1702_3440_1_2913 n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4796 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (ec1702_3440_1_1495 I A C) ec1702_3440_1_1823 → @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1943 ec1702_3440_1_1823) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4224 I A ec_h0 C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_1943 ec1702_3440_1_1823 (ec1702_3440_1_4227 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1863 (nat_lit 20) (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_380 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2819 I A C) (ec1702_3440_1_4757 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4798 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1429 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_2959 n) (ec1702_3440_1_1429 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_2959 n) (ec1702_3440_1_1429 I A C)).1 (ec1702_3440_1_4789 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4805 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_3552 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_3481 n (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_4747 n) (ec1702_3440_1_4418 I A C) (ec1702_3440_1_4599 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4807 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3199 I A C)) (ec1702_3440_1_4443 I A ec_h0 C n H u)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_79 (ec1702_3440_1_3199 I A C) (ec1702_3440_1_4443 I A ec_h0 C n H u) (ec1702_3440_1_4433 I A ec_h0 C n H u) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_4437 I A ec_h0 C n H u) (ec1702_3440_1_4421 I A ec_h0 C n H u) (ec1702_3440_1_2372 n) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_4403 I A ec_h0 C n H u) (ec1702_3440_1_4361 I A ec_h0 C n H u) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_4354 I A ec_h0 C n H u) (ec1702_3440_1_4283 I A ec_h0 C n H u) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_4252 I A ec_h0 C n H u) (ec1702_3440_1_4139 I A ec_h0 C n H u) (ec1702_3440_1_3362 I A C n) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3732 I A ec_h0 C n H u) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_3675 I A C) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3364 I A C n) (@ec1702_3440_1_3238 I A C (ec1702_3440_1_3228 I A C) ec1702_3440_1_873 (ec1702_3440_1_2604 I A C) (@ec1702_3440_1_27 (ec1702_3440_1_2901 I A C) ec1702_3440_1_873 (ec1702_3440_1_2925 I A C) ec1702_3440_1_873 ec1702_3440_1_873 (@ec1702_3440_1_81 ec1702_3440_1_652 ec1702_3440_1_866 (ec1702_3440_1_1433 I A C) ec1702_3440_1_874 (@ec1702_3440_1_472 (ec1702_3440_1_1402 ec1702_3440_1_866) (nat_lit 0) (@ec1702_3440_1_1322 ec1702_3440_1_652 ec1702_3440_1_866 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec1702_3440_1_1213 ec1702_3440_1_639 ec1702_3440_1_1748 ec1702_3440_1_174))) ec1702_3440_1_1055))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4816 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_108 (ec1702_3440_1_776 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1419 I A ec_h0 ec_h1 ec_h2 C u) (fun (_a : Int) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (Real.log (ec1702_3440_1_115 _a))) (ec1702_3440_1_2313 I A ec_h0 C u))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label.eq_5 I A C ec_h0 ec_h1 ec_h2 u))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u))) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u))) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_108 (ec1702_3440_1_755 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u) (fun (_a : Int) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log (ec1702_3440_1_115 _a)) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label.eq_6 I A C ec_h0 ec_h1 ec_h2 u))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u))) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u))) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_6 (ec1702_3440_1_903 (ec1702_3440_1_1636 I A ec_h0 ec_h1 C u)) (ec1702_3440_1_2788 I A ec_h0 ec_h1 C u) (fun (_a : Real) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 (Real.log _a) (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_333 (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u) (ec1702_3440_1_610 I A ec_h0 C u)))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_1577 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_6 (ec1702_3440_1_903 (ec1702_3440_1_1419 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2653 I A ec_h0 ec_h1 ec_h2 C u) (fun (_a : Real) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (Real.log _a)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_333 (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_610 I A ec_h0 C u)))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_3031 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_6 (Real.log (ec1702_3440_1_372 (ec1702_3440_1_1330 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1159 I A ec_h0 C u))) (ec1702_3440_1_2129 I A ec_h0 ec_h1 C u) (fun (_a : Real) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_1163 _a (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@Real.log_mul (ec1702_3440_1_1330 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1159 I A ec_h0 C u) (@Iff.mpr (@Ne.{1} Real (ec1702_3440_1_1330 I A ec_h0 ec_h1 C u) ec1702_3440_1_1233) (@Ne.{1} Int (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u) ec1702_3440_1_281) (@ec1702_3440_1_1158 (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.j_ne I A ec_h0 ec_h1 ec_h2 C H u t (ec1702_3440_1_177 I A C))) (ec1702_3440_1_3048 I A ec_h0 ec_h1 ec_h2 C H u t)))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_1958 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_2670 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_1958 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u)))) (@ec1702_3440_1_6 (Real.log (ec1702_3440_1_372 (ec1702_3440_1_1129 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1159 I A ec_h0 C u))) (ec1702_3440_1_1958 I A ec_h0 ec_h1 ec_h2 C u) (fun (_a : Real) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u _a) (ec1702_3440_1_2313 I A ec_h0 C u))) (@Real.log_mul (ec1702_3440_1_1129 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1159 I A ec_h0 C u) (@Iff.mpr (@Ne.{1} Real (ec1702_3440_1_1129 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_1233) (@Ne.{1} Int (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_281) (@ec1702_3440_1_1158 (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.linear_ne I A ec_h0 ec_h1 ec_h2 C H u t)) (ec1702_3440_1_3048 I A ec_h0 ec_h1 ec_h2 C H u t)))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_1958 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 (ec1702_3440_1_2663 I A ec_h0 ec_h1 C u (ec1702_3440_1_1958 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_2313 I A ec_h0 C u))) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u))) (@ec1702_3440_1_6 (ec1702_3440_1_828 (ec1702_3440_1_1202 (ec1702_3440_1_1358 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1164 I A ec_h0 C u)) (ec1702_3440_1_1202 (ec1702_3440_1_1146 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1164 I A ec_h0 C u))) (ec1702_3440_1_2234 I A ec_h0 ec_h1 ec_h2 C u) (fun (_a : Real) ↦ ec1702_3440_1_2133 I A C n H (ec1702_3440_1_1163 _a (ec1702_3440_1_2313 I A ec_h0 C u))) (@add_sub_add_right_eq_sub.{0} Real Real.instAddGroup (ec1702_3440_1_1358 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1146 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1164 I A ec_h0 C u)))) (@Eq.mpr.{0} (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_398 (ec1702_3440_1_2354 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_398 (ec1702_3440_1_2354 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u))) (@ec1702_3440_1_6 (ec1702_3440_1_1477 (ec1702_3440_1_1276 (ec1702_3440_1_362 I A C) n) H) (ec1702_3440_1_2354 I A C n H) (ec1702_3440_1_3419 I A ec_h0 ec_h1 ec_h2 C u) (@div_mul_eq_mul_div.{0} Real ec1702_3440_1_377 (ec1702_3440_1_362 I A C) n H))) (@Eq.mpr.{0} (ec1702_3440_1_398 (ec1702_3440_1_2354 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_398 (ec1702_3440_1_1739 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_398 (ec1702_3440_1_2354 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_398 (ec1702_3440_1_1739 I A C n H) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u))) (@ec1702_3440_1_6 (ec1702_3440_1_582 (ec1702_3440_1_1352 I A C H) n) (ec1702_3440_1_1739 I A C n H) (ec1702_3440_1_3419 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_670 I A C H n))) (@ec1702_3440_1_117 (ec1702_3440_1_1350 I A C (ec1702_3440_1_700 n H)) (ec1702_3440_1_1350 I A C (ec1702_3440_1_1097 I A ec_h0 ec_h1 C u c)) (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u) (@mul_le_mul_of_nonneg_left.{0} Real Real.instMul ec1702_3440_1_251 Real.instPreorder (ec1702_3440_1_1107 I A C) (ec1702_3440_1_700 n H) (ec1702_3440_1_1097 I A ec_h0 ec_h1 C u c) ec1702_3440_1_240 (@ec1702_3440_1_93 (ec1702_3440_1_700 n H) (ec1702_3440_1_1097 I A ec_h0 ec_h1 C u c) gt) (@Nat.cast_nonneg.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (ec1702_3440_1_184 I A C))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.compare I A ec_h0 ec_h1 ec_h2 C H u t c hc))))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4824 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec1702_3440_1_502 I A C)) (Nat.mul (nat_lit 3) ec1702_3440_1_1970) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4274 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1970 (nat_lit 3) (ec1702_3440_1_4779 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4825 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec1702_3440_1_502 I A C))) (Nat.mul (nat_lit 20) ec1702_3440_1_1978) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4276 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1978 (nat_lit 20) (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_514 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3022 I A ec_h0 C) (ec1702_3440_1_4768 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4830 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (ec1702_3440_1_1495 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 ec1702_3440_1_317) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_317 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2280 I ec_h0) (ec1702_3440_1_4778 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4841 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real n (ec1702_3440_1_2952 n) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_2952 n)) (ec1702_3440_1_3717 I A C n) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) n) (ec1702_3440_1_3717 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_3750 I A C n n (ec1702_3440_1_2952 n) (ec1702_3440_1_3717 I A C n) (ec1702_3440_1_4805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4847 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_1688 I A ec_h0 C H u) (ec1702_3440_1_3278 I A ec_h0 C H u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_3278 I A ec_h0 C H u)) (ec1702_3440_1_3804 I A ec_h0 C n H u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) (ec1702_3440_1_1688 I A ec_h0 C H u)) (ec1702_3440_1_3804 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_3750 I A C n (ec1702_3440_1_1688 I A ec_h0 C H u) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4866 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (ec1702_3440_1_295 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 ec1702_3440_1_213) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_213 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_1870 (ec1702_3440_1_4831 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4870 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (ec1702_3440_1_1495 I A C) ec1702_3440_1_1933 → @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2073 ec1702_3440_1_1933) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4270 I A ec_h0 C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2073 ec1702_3440_1_1933 (ec1702_3440_1_4825 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4877 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4398 I A ec_h0 C n H u) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4193 I A ec_h0 C n H u))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_91 (ec1702_3440_1_4398 I A ec_h0 C n H u) (ec1702_3440_1_4193 I A ec_h0 C n H u) (ec1702_3440_1_4433 I A ec_h0 C n H u) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_79 (ec1702_3440_1_4365 I A ec_h0 C n H u) (ec1702_3440_1_4193 I A ec_h0 C n H u) (ec1702_3440_1_4421 I A ec_h0 C n H u) (ec1702_3440_1_2372 n) (@ec1702_3440_1_91 (ec1702_3440_1_4365 I A ec_h0 C n H u) (ec1702_3440_1_3951 I A ec_h0 C n H u) (ec1702_3440_1_4361 I A ec_h0 C n H u) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_4291 I A ec_h0 C n H u) (ec1702_3440_1_3951 I A ec_h0 C n H u) (ec1702_3440_1_4283 I A ec_h0 C n H u) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_91 (ec1702_3440_1_4291 I A ec_h0 C n H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_4139 I A ec_h0 C n H u) (ec1702_3440_1_3362 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_4086 I A ec_h0 C n H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3732 I A ec_h0 C n H u) (@ec1702_3440_1_79 (ec1702_3440_1_3839 I A ec_h0 C H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3364 I A C n) (@ec1702_3440_1_27 (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3464 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3019 I A C) (ec1702_3440_1_4092 I A ec_h0 C H u) (ec1702_3440_1_3053 I A C))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4887 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_2952 n)) (ec1702_3440_1_3717 I A C n) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) n) (ec1702_3440_1_3717 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4841 I A C n (ec1702_3440_1_4399 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4891 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_2959 n) (ec1702_3440_1_1429 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4798 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2274 I A C (ec1702_3440_1_4517 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_2567 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4905 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 ec1702_3440_1_12) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_12 ec1702_3440_1_1342 ec1702_3440_1_750 (ec1702_3440_1_4864 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4910 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_1740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306) (Nat.add ec1702_3440_1_1868 ec1702_3440_1_1740) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4273 I A ec_h0 C n (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306 ec1702_3440_1_1868 ec1702_3440_1_1740 (ec1702_3440_1_4866 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4916 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u))) (@congrArg.{1, 1} Prop Prop (ec1702_3440_1_398 (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_1206 (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u) H)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u)) (fun (_a : Prop) ↦ _a) (@propext (ec1702_3440_1_398 (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_1206 (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u) H)) (ec1702_3440_1_2133 I A C n H (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u)) (@le_div_iff₀.{0} Real ec1702_3440_1_350 Real.partialOrder (@MulPosReflectLE.toMulPosReflectLT.{0} Real ec1702_3440_1_24 Real.partialOrder (@MulPosStrictMono.toMulPosReflectLE.{0} Real ec1702_3440_1_216 ec1702_3440_1_251 Real.linearOrder (@IsStrictOrderedRing.toMulPosStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u) H (ec1702_3440_1_2319 I A ec_h0 ec_h2 C n H h))))) (ec1702_3440_1_4816 I A ec_h0 ec_h1 ec_h2 C n H u t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4922 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_3278 I A ec_h0 C H u)) (ec1702_3440_1_3804 I A ec_h0 C n H u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) (ec1702_3440_1_1688 I A ec_h0 C H u)) (ec1702_3440_1_3804 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_4847 I A ec_h0 C n H u (ec1702_3440_1_4496 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4932 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec1702_3440_1_3416 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4428 I A ec_h0 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_110 (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u) (ec1702_3440_1_3416 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4428 I A ec_h0 C n H u) (@ec1702_3440_1_1747 H (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2737 I A ec_h0 ec_h1 ec_h2 C u) (@ec1702_3440_1_77 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 ec1702_3440_1_866 ec1702_3440_1_652 ec1702_3440_1_3561)) (@ec1702_3440_1_2463 n (ec1702_3440_1_4421 I A ec_h0 C n H u) (ec1702_3440_1_2329 n) (ec1702_3440_1_4419 I A ec_h0 C n H u) (ec1702_3440_1_3709 n) (@ec1702_3440_1_110 (ec1702_3440_1_3622 I A C n) (ec1702_3440_1_4361 I A ec_h0 C n H u) (ec1702_3440_1_3605 I A C n) (ec1702_3440_1_4357 I A ec_h0 C n H u) (@ec1702_3440_1_1157 n (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3353 I A C n) (ec1702_3440_1_4043 I A C n)) (@ec1702_3440_1_110 (ec1702_3440_1_3226 I A C n) (ec1702_3440_1_4283 I A ec_h0 C n H u) (ec1702_3440_1_3202 I A C n) (ec1702_3440_1_4278 I A ec_h0 C n H u) (@ec1702_3440_1_1157 n (ec1702_3440_1_2604 I A C) (ec1702_3440_1_2537 I A C) (ec1702_3440_1_3731 I A C)) (@ec1702_3440_1_110 (ec1702_3440_1_3362 I A C n) (ec1702_3440_1_4139 I A ec_h0 C n H u) (ec1702_3440_1_3352 I A C n) (ec1702_3440_1_4129 I A ec_h0 C n H u) (@ec1702_3440_1_1317 n ec1702_3440_1_880 (ec1702_3440_1_2597 I A C) (ec1702_3440_1_2524 I A C) (ec1702_3440_1_3727 I A C)) (@ec1702_3440_1_110 (ec1702_3440_1_3732 I A ec_h0 C n H u) (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3723 I A ec_h0 C n H u) (ec1702_3440_1_3796 I A C n) (@ec1702_3440_1_1753 n (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_3464 I A ec_h0 C H u) (ec1702_3440_1_4070 I A ec_h0 C H u)) (@ec1702_3440_1_110 (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3353 I A C n) (ec1702_3440_1_2986 I A C) (ec1702_3440_1_4043 I A C n) (@ec1702_3440_1_110 (ec1702_3440_1_2604 I A C) ec1702_3440_1_873 (ec1702_3440_1_2537 I A C) ec1702_3440_1_873 (ec1702_3440_1_3731 I A C) ec1702_3440_1_146)))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4935 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4268 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58429456)) (ec1702_3440_1_4907 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4940 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_1777) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4276 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_1777 (nat_lit 594) (ec1702_3440_1_4906 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4945 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3416 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4428 I A ec_h0 C n H u))) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_27 (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4433 I A ec_h0 C n H u) (ec1702_3440_1_3416 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4428 I A ec_h0 C n H u) ec1702_3440_1_873 (@ec1702_3440_1_81 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2737 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1228 H) ec1702_3440_1_880 (ec1702_3440_1_1459 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 ec1702_3440_1_3594)) (@ec1702_3440_1_2471 n (ec1702_3440_1_4421 I A ec_h0 C n H u) (ec1702_3440_1_2329 n) (ec1702_3440_1_4419 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3742 n) (@ec1702_3440_1_27 (ec1702_3440_1_3622 I A C n) (ec1702_3440_1_4361 I A ec_h0 C n H u) (ec1702_3440_1_3605 I A C n) (ec1702_3440_1_4357 I A ec_h0 C n H u) ec1702_3440_1_873 (@ec1702_3440_1_81 (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3353 I A C n) n ec1702_3440_1_880 (ec1702_3440_1_4055 I A C n)) (@ec1702_3440_1_27 (ec1702_3440_1_3226 I A C n) (ec1702_3440_1_4283 I A ec_h0 C n H u) (ec1702_3440_1_3202 I A C n) (ec1702_3440_1_4278 I A ec_h0 C n H u) ec1702_3440_1_873 (@ec1702_3440_1_81 (ec1702_3440_1_2604 I A C) (ec1702_3440_1_2537 I A C) n ec1702_3440_1_880 (ec1702_3440_1_3759 I A C)) (@ec1702_3440_1_27 (ec1702_3440_1_3362 I A C n) (ec1702_3440_1_4139 I A ec_h0 C n H u) (ec1702_3440_1_3352 I A C n) (ec1702_3440_1_4129 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3524 I A C n ec1702_3440_1_880 (ec1702_3440_1_3762 I A C)) (@ec1702_3440_1_27 (ec1702_3440_1_3732 I A ec_h0 C n H u) (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3723 I A ec_h0 C n H u) (ec1702_3440_1_3796 I A C n) ec1702_3440_1_873 (@ec1702_3440_1_81 (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_3464 I A ec_h0 C H u) (ec1702_3440_1_1225 n) ec1702_3440_1_876 (ec1702_3440_1_4092 I A ec_h0 C H u)) (@ec1702_3440_1_27 (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3353 I A C n) (ec1702_3440_1_2986 I A C) ec1702_3440_1_873 (ec1702_3440_1_4055 I A C n) (@ec1702_3440_1_27 (ec1702_3440_1_2604 I A C) ec1702_3440_1_873 (ec1702_3440_1_2537 I A C) ec1702_3440_1_873 ec1702_3440_1_873 (ec1702_3440_1_3759 I A C) ec1702_3440_1_1055)))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4954 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (ec1702_3440_1_4443 I A ec_h0 C n H u))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_91 (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4443 I A ec_h0 C n H u) (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_866 (ec1702_3440_1_4807 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4967 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_1829 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1727 ec1702_3440_1_1829) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4270 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1727 ec1702_3440_1_1829 (ec1702_3440_1_4935 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4970 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_291 ec1702_3440_1_2674 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1864 ec1702_3440_1_2674) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4272 I A ec_h0 C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1864 ec1702_3440_1_2674 (ec1702_3440_1_4940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4977 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_1473 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_3690 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4728 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4729 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4983 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2636 I A ec_h0 C H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2636 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2636 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u))) (@ec1702_3440_1_6 (ec1702_3440_1_3528 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u) (fun (_a : Real) ↦ ec1702_3440_1_1290 I A C n _a) (@Eq.symm.{1} Real (ec1702_3440_1_3436 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3528 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_21 (ec1702_3440_1_2178 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2313 I A ec_h0 C u) H)))) (ec1702_3440_1_4916 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4996 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1740) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4277 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4265 I A ec_h0 C n)) (ec1702_3440_1_4936 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4997 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1740) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4996 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5005 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2137 n) (ec1702_3440_1_1688 I A ec_h0 C H u)) (ec1702_3440_1_3919 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_65 (ec1702_3440_1_2137 n) (ec1702_3440_1_3381 n) (ec1702_3440_1_1688 I A ec_h0 C H u) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3919 I A ec_h0 C n H u) (@ec1702_3440_1_123 ec1702_3440_1_306 ec1702_3440_1_1866 (ec1702_3440_1_1722 n) (ec1702_3440_1_3150 n) (ec1702_3440_1_3381 n) ec1702_3440_1_1678 (ec1702_3440_1_4747 n) (@ec1702_3440_1_1101 (ec1702_3440_1_3150 n) (ec1702_3440_1_3150 n) ec1702_3440_1_866 (ec1702_3440_1_70 (ec1702_3440_1_3150 n)))) (ec1702_3440_1_4496 I A ec_h0 C H u) (@ec1702_3440_1_1131 (ec1702_3440_1_3150 n) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3645 I A ec_h0 C n H u) (ec1702_3440_1_3919 I A ec_h0 C n H u) (@ec1702_3440_1_1118 (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3820 I A ec_h0 C H u) ec1702_3440_1_1090 (ec1702_3440_1_3307 I A ec_h0 C H u)) (@ec1702_3440_1_3035 n (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3645 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3645 I A ec_h0 C n H u) (@ec1702_3440_1_2890 n (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3543 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3645 I A ec_h0 C n H u) (@ec1702_3440_1_1072 (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_1225 n) ec1702_3440_1_876 (ec1702_3440_1_3820 I A ec_h0 C H u)) (ec1702_3440_1_2885 n) (ec1702_3440_1_3654 I A ec_h0 C n H u)) (ec1702_3440_1_3305 I A ec_h0 C H u) (ec1702_3440_1_3654 I A ec_h0 C n H u)) (@ec1702_3440_1_91 (ec1702_3440_1_3278 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3543 I A ec_h0 C n H u) (ec1702_3440_1_3307 I A ec_h0 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5018 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) n) (ec1702_3440_1_3717 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4887 I A C n (@ec1702_3440_1_3498 I A C n (ec1702_3440_1_2952 n) (ec1702_3440_1_3717 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3717 I A C n) (@ec1702_3440_1_3391 I A C n (ec1702_3440_1_2372 n) ec1702_3440_1_873 (ec1702_3440_1_3622 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3717 I A C n) (@ec1702_3440_1_99 (ec1702_3440_1_3364 I A C n) ec1702_3440_1_866 (ec1702_3440_1_3364 I A C n) n ec1702_3440_1_880 (@ec1702_3440_1_2668 I A C ec1702_3440_1_866 (ec1702_3440_1_2597 I A C) (ec1702_3440_1_1225 n) ec1702_3440_1_876 (ec1702_3440_1_3745 I A C))) (ec1702_3440_1_3387 I A C n) (ec1702_3440_1_3722 I A C n)) (ec1702_3440_1_2983 n) (ec1702_3440_1_3722 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5022 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4037 I A C n) (Nat.add ec1702_3440_1_1115 ec1702_3440_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4042 I A C n ec1702_3440_1_1115 ec1702_3440_1_1784 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4037 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2002 I A C n) (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_4041 I A C n) (ec1702_3440_1_4034 I A C n ec1702_3440_1_214 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3945 I A C n) (ec1702_3440_1_4039 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4721 I A ec_h0 ec_h2 C n H h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4037 I A C n) (ec1702_3440_1_3581 I A C n) (ec1702_3440_1_3612 I A C n) ec1702_3440_1_1479 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4037 I A C n) (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_683 ec1702_3440_1_989 (ec1702_3440_1_4036 I A C n ec1702_3440_1_96 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3633 I A C n) (ec1702_3440_1_4447 I A C n)) (ec1702_3440_1_4036 I A C n ec1702_3440_1_214 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3945 I A C n) (ec1702_3440_1_4039 I A C n))) (ec1702_3440_1_4034 I A C n (nat_lit 1) (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4577 I A C n)) (ec1702_3440_1_3582 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5027 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 2650621)) ec1702_3440_1_1798) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_1798 Bool.true (nat_lit 2650621) (ec1702_3440_1_4997 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5028 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4037 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_816) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4037 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3306 I A C n) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_4041 I A C n) (ec1702_3440_1_4034 I A C n ec1702_3440_1_96 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3633 I A C n) (ec1702_3440_1_4447 I A C n)) (ec1702_3440_1_4891 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5035 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1491 I A C) (ec1702_3440_1_1494 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2255 ec1702_3440_1_2302) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4271 I A ec_h0 C n (ec1702_3440_1_1491 I A C) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2255 ec1702_3440_1_2302 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1219 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3872 I A ec_h0 C) (ec1702_3440_1_4730 I A ec_h0 C n)) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1269 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3950 I A ec_h0 C) (ec1702_3440_1_4717 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5037 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2636 I A ec_h0 C H u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2636 I A ec_h0 C H u)))) (@ec1702_3440_1_6 (ec1702_3440_1_2646 I A ec_h0 C H u) (ec1702_3440_1_2636 I A ec_h0 C H u) (fun (_a : Real) ↦ ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u _a)) (@Eq.symm.{1} Real (ec1702_3440_1_2636 I A ec_h0 C H u) (ec1702_3440_1_2646 I A ec_h0 C H u) (ec1702_3440_1_670 I A C (ec1702_3440_1_1604 I A ec_h0 C u) H)))) (ec1702_3440_1_4983 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5038 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2255 ec1702_3440_1_2302) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5035 I A ec_h0 C n (ec1702_3440_1_2595 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5040 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1491 I A C) (ec1702_3440_1_1494 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2037 ec1702_3440_1_2115) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4225 I A ec_h0 C n (ec1702_3440_1_1491 I A C) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2037 ec1702_3440_1_2115 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_991 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3715 I A ec_h0 C) (ec1702_3440_1_4731 I A ec_h0 C n)) (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1094 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3830 I A ec_h0 C) (ec1702_3440_1_4722 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5044 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2037 ec1702_3440_1_2115) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5040 I A ec_h0 C n (ec1702_3440_1_2595 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5046 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4398 I A ec_h0 C n H u)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4317 I A ec_h0 ec_h1 ec_h2 C n H u))) (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_27 (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4398 I A ec_h0 C n H u) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4317 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) (@ec1702_3440_1_81 (ec1702_3440_1_2824 H) (ec1702_3440_1_2801 H) (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 (ec1702_3440_1_1459 (ec1702_3440_1_1228 H) ec1702_3440_1_880 ec1702_3440_1_3594)) (ec1702_3440_1_4877 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5047 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4037 I A C n) ec1702_3440_1_2308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4037 I A C n) (Nat.add ec1702_3440_1_981 ec1702_3440_1_2308) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4042 I A C n ec1702_3440_1_981 ec1702_3440_1_2308 Bool.true Bool.false (ec1702_3440_1_5028 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5050 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec1702_3440_1_866 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec1702_3440_1_652 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_1127 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_652 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_3561 (ec1702_3440_1_4932 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5056 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_2857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1905 ec1702_3440_1_2857) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_1905 ec1702_3440_1_2857 Bool.true Bool.false (ec1702_3440_1_5027 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5057 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2309 I A C n) (ec1702_3440_1_1688 I A ec_h0 C H u)) (ec1702_3440_1_3804 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_4922 I A ec_h0 C n H u (@ec1702_3440_1_3498 I A C n (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3804 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3804 I A ec_h0 C n H u) (@ec1702_3440_1_3391 I A C n (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3732 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3804 I A ec_h0 C n H u) (@ec1702_3440_1_2668 I A C (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_1225 n) ec1702_3440_1_876 (ec1702_3440_1_4101 I A ec_h0 C H u)) (ec1702_3440_1_3387 I A C n) (ec1702_3440_1_3819 I A ec_h0 C n H u)) (ec1702_3440_1_3305 I A ec_h0 C H u) (ec1702_3440_1_3819 I A ec_h0 C n H u))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5058 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3228 I A C)) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_1473 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1926 I A C)) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_3690 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_1926 I A C) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4728 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4752 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5064 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_652 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u))) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_27 ec1702_3440_1_866 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_652 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_873 ec1702_3440_1_3594 (ec1702_3440_1_4945 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5068 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3205) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3205 Bool.false (nat_lit 65535) (ec1702_3440_1_5038 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5070 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 15)) ec1702_3440_1_3069) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3069 Bool.false (nat_lit 15) (ec1702_3440_1_5044 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5076 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_1473 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_4977 I A ec_h0 ec_h1 ec_h2 C H u (@ec1702_3440_1_3590 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3512 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_873) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_110 (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (@ec1702_3440_1_77 (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880 (ec1702_3440_1_2824 H) (ec1702_3440_1_2801 H) (@ec1702_3440_1_1747 H ec1702_3440_1_866 ec1702_3440_1_652 ec1702_3440_1_3561)) ec1702_3440_1_146) (@ec1702_3440_1_91 (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_873 (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3589 I A ec_h0 ec_h1 ec_h2 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5078 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2733 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u)))) (@ec1702_3440_1_6 (ec1702_3440_1_2821 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2576 I A ec_h0 ec_h1 ec_h2 C H u) (fun (_a : Real) ↦ ec1702_3440_1_1290 I A C n (ec1702_3440_1_358 _a (ec1702_3440_1_2642 I A ec_h0 C H u))) (@Eq.symm.{1} Real (ec1702_3440_1_2576 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2821 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_21 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) H)))) (ec1702_3440_1_5037 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5079 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1864 ec1702_3440_1_2674) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4970 I A ec_h0 C n (ec1702_3440_1_4274 I A ec_h0 C n ec1702_3440_1_182 ec1702_3440_1_2619 (nat_lit 256) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1620 ec1702_3440_1_182 (ec1702_3440_1_4200 I A ec_h0 C n) (ec1702_3440_1_4266 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5083 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1864 ec1702_3440_1_2674) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5079 I A ec_h0 C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5104 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3164 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3247 ec1702_3440_1_3164) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3247 ec1702_3440_1_3164 Bool.false Bool.false (ec1702_3440_1_5068 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5113 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 4351)) ec1702_3440_1_3214) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3214 Bool.false (nat_lit 4351) (ec1702_3440_1_5083 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5128 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @Eq.mpr.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u))) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2642 I A ec_h0 C H u)))) (@ec1702_3440_1_6 (ec1702_3440_1_2152 I A ec_h0 C H u) (ec1702_3440_1_2174 I A ec_h0 C H u) (fun (_a : Real) ↦ ec1702_3440_1_1290 I A C n (ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_1041 I A C _a))) (@Eq.symm.{1} Real (ec1702_3440_1_2174 I A ec_h0 C H u) (ec1702_3440_1_2152 I A ec_h0 C H u) (@Finset.sum_div.{0, 0} I Real ec1702_3440_1_256 (ec1702_3440_1_25 I ec_h0) (ec1702_3440_1_1044 I A C u) H)))) (ec1702_3440_1_5078 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5132 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_2117 I A ec_h0 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u)) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_2475 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2117 I A ec_h0 C H u)) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_32 (ec1702_3440_1_2475 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2117 I A ec_h0 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_5076 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5137 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_1473 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1926 I A C)) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5058 I A ec_h0 ec_h1 ec_h2 C H u (@ec1702_3440_1_3590 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3199 I A C) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_110 (ec1702_3440_1_2925 I A C) ec1702_3440_1_873 (ec1702_3440_1_2901 I A C) ec1702_3440_1_873 (@ec1702_3440_1_77 (ec1702_3440_1_1433 I A C) ec1702_3440_1_874 ec1702_3440_1_866 ec1702_3440_1_652 ec1702_3440_1_3561) ec1702_3440_1_146) (@ec1702_3440_1_1101 (ec1702_3440_1_3199 I A C) (ec1702_3440_1_3199 I A C) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_70 (ec1702_3440_1_3199 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5139 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → ec1702_3440_1_1290 I A C n (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @id.{0} (ec1702_3440_1_1290 I A C n (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_5128 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5166 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec1702_3440_1_3724 I A C n) (ec1702_3440_1_1205 I A C n) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3724 I A C n)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ (fun x_perm0 => @add_le_add.{0} Real Real.instAdd Real.instPreorder ec1702_3440_1_197 ec1702_3440_1_193 (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3724 I A C n) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_5139 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt) x_perm0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5170 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3296 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3243 ec1702_3440_1_3296) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3243 ec1702_3440_1_3296 Bool.false Bool.true (ec1702_3440_1_5113 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5192 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (ec1702_3440_1_4426 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_79 (ec1702_3440_1_4426 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_866 (ec1702_3440_1_5046 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5211 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2317 ec1702_3440_1_2059) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4271 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_2317 ec1702_3440_1_2059 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1269 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3950 I A ec_h0 C) (ec1702_3440_1_4717 I A ec_h0 C n)) (ec1702_3440_1_4824 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5212 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2317 ec1702_3440_1_2059) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5211 I A ec_h0 C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5223 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_1402 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u))) ec1702_3440_1_873 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_40 (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_1402 (ec1702_3440_1_4454 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 (ec1702_3440_1_5050 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5236 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3055 ec1702_3440_1_3256) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3055 ec1702_3440_1_3256 Bool.false Bool.false (ec1702_3440_1_5198 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5243 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3144) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3144 Bool.false (nat_lit 65535) (ec1702_3440_1_5212 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5268 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_4006 I A ec_h0 C n H u) (ec1702_3440_1_4453 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4453 I A ec_h0 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2823 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4006 I A ec_h0 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_2823 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4006 I A ec_h0 C n H u) (ec1702_3440_1_4453 I A ec_h0 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_5137 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5282 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3824 n) (ec1702_3440_1_3020 I A C)) (ec1702_3440_1_4008 I A C n) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2959 n) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4008 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_65 (ec1702_3440_1_2959 n) (ec1702_3440_1_3824 n) (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_4008 I A C n) (ec1702_3440_1_5259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5314 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1943 ec1702_3440_1_1823) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4796 I A ec_h0 C n (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_191 (ec1702_3440_1_1495 I A C) ec1702_3440_1_1879 (ec1702_3440_1_4766 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5318 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1943 ec1702_3440_1_1823) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5314 I A ec_h0 C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5328 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3824 n) (ec1702_3440_1_3020 I A C)) (ec1702_3440_1_4008 I A C n) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2959 n) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4008 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5282 I A C n (ec1702_3440_1_4418 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5342 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u)) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_2475 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2117 I A ec_h0 C H u)) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5132 I A ec_h0 ec_h1 ec_h2 C H u (@ec1702_3440_1_65 (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_1688 I A ec_h0 C H u) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_4418 I A C) (ec1702_3440_1_4496 I A ec_h0 C H u) (@ec1702_3440_1_2905 I A C (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3602 I A ec_h0 C H u) (@ec1702_3440_1_2687 I A C (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3483 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_4101 I A ec_h0 C H u) (ec1702_3440_1_2665 I A C) (ec1702_3440_1_3608 I A ec_h0 C H u)) (ec1702_3440_1_3305 I A ec_h0 C H u) (ec1702_3440_1_3608 I A ec_h0 C H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5343 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 15)) ec1702_3440_1_2914) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_2914 Bool.false (nat_lit 15) (ec1702_3440_1_5318 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5361 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3097 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2938 ec1702_3440_1_3097) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_2938 ec1702_3440_1_3097 Bool.false Bool.false (ec1702_3440_1_5343 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5380 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2073 ec1702_3440_1_1933) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4870 I A ec_h0 C n (ec1702_3440_1_4830 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5382 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2073 ec1702_3440_1_1933) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5380 I A ec_h0 C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5384 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3150 n) (ec1702_3440_1_3919 I A ec_h0 C n H u)) (ec1702_3440_1_4050 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) (ec1702_3440_1_3008 I A ec_h0 C n H u)) (ec1702_3440_1_4050 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_3488 n (ec1702_3440_1_3008 I A ec_h0 C n H u) (ec1702_3440_1_3919 I A ec_h0 C n H u) (ec1702_3440_1_4050 I A ec_h0 C n H u) (ec1702_3440_1_4747 n) (ec1702_3440_1_5005 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5401 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_2994) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_2994 Bool.false (nat_lit 65535) (ec1702_3440_1_5382 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5417 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) (ec1702_3440_1_3008 I A ec_h0 C n H u)) (ec1702_3440_1_4050 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5384 I A ec_h0 C n H u (@ec1702_3440_1_1101 (ec1702_3440_1_3919 I A ec_h0 C n H u) (ec1702_3440_1_3919 I A ec_h0 C n H u) (ec1702_3440_1_2836 n) (ec1702_3440_1_70 (ec1702_3440_1_3919 I A ec_h0 C n H u)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5429 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3026 ec1702_3440_1_3356) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3026 ec1702_3440_1_3356 Bool.false Bool.false (ec1702_3440_1_5401 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5433 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_2475 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_2117 I A ec_h0 C H u)) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5342 I A ec_h0 ec_h1 ec_h2 C H u (@ec1702_3440_1_40 (ec1702_3440_1_3955 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_110 (ec1702_3440_1_3483 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3464 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_4070 I A ec_h0 C H u) ec1702_3440_1_146) (@ec1702_3440_1_79 (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3964 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_1101 (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_70 (ec1702_3440_1_3587 I A ec_h0 C H u)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5446 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4050 I A ec_h0 C n H u) (ec1702_3440_1_3020 I A C)) (ec1702_3440_1_4241 I A ec_h0 C n H u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3399 I A ec_h0 C n H u) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4241 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_65 (ec1702_3440_1_3399 I A ec_h0 C n H u) (ec1702_3440_1_4050 I A ec_h0 C n H u) (ec1702_3440_1_362 I A C) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_4241 I A ec_h0 C n H u) (ec1702_3440_1_5417 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5456 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306) (Nat.add ec1702_3440_1_1868 ec1702_3440_1_1740) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4910 I A ec_h0 C n (ec1702_3440_1_4936 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5469 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3550 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3550 I A C n)) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n)) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_5433 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5470 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4050 I A ec_h0 C n H u) (ec1702_3440_1_3020 I A C)) (ec1702_3440_1_4241 I A ec_h0 C n H u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3399 I A ec_h0 C n H u) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4241 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5446 I A ec_h0 C n H u (ec1702_3440_1_4418 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5472 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1727 ec1702_3440_1_1829) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4967 I A ec_h0 C n (ec1702_3440_1_4905 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5474 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1727 ec1702_3440_1_1829) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5472 I A ec_h0 C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5475 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2959 n) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4008 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5328 I A C n (@ec1702_3440_1_39 (ec1702_3440_1_3317 n) (ec1702_3440_1_3150 n) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3717 I A C n) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_4008 I A C n) (@ec1702_3440_1_69 (ec1702_3440_1_3317 n) (ec1702_3440_1_2597 I A C) ec1702_3440_1_873 (ec1702_3440_1_3622 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3717 I A C n) (@ec1702_3440_1_19 (ec1702_3440_1_2836 n) (ec1702_3440_1_2597 I A C) (ec1702_3440_1_3364 I A C n) n ec1702_3440_1_880 (ec1702_3440_1_4084 I A C n)) (ec1702_3440_1_28 (ec1702_3440_1_3317 n)) (ec1702_3440_1_3722 I A C n)) (ec1702_3440_1_4599 I A C n) (@ec1702_3440_1_1101 (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_3622 I A C n) (ec1702_3440_1_70 (ec1702_3440_1_3552 I A C n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5498 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3699199)) ec1702_3440_1_2793) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_2793 Bool.false (nat_lit 3699199) (ec1702_3440_1_5474 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5509 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3957 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4008 I A C n) (ec1702_3440_1_3957 I A C n)) (ec1702_3440_1_4314 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3143 I A C n) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4314 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3143 I A C n) (ec1702_3440_1_4008 I A C n) (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3957 I A C n) (ec1702_3440_1_4314 I A C n) (ec1702_3440_1_5475 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5553 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3055 ec1702_3440_1_3256) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5236 I A ec_h0 C n (ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3236 Bool.false (nat_lit 255) (ec1702_3440_1_4224 I A ec_h0 C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2351 ec1702_3440_1_2273 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1409 ec1702_3440_1_165 (ec1702_3440_1_4089 I A ec_h0 C n) (ec1702_3440_1_4653 I A ec_h0 C n)) (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1265 ec1702_3440_1_1332 (ec1702_3440_1_3965 I A ec_h0 C) (ec1702_3440_1_4695 I A ec_h0 C n)) ec1702_3440_1_1508))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5576 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4037 I A C n) (Nat.add ec1702_3440_1_981 ec1702_3440_1_2308) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5047 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5022 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5648 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4153 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3550 I A C n)) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n)) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5469 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_4725 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5666 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3612 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_4020 I A C n) ec1702_3440_1_2723 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3612 I A C n) (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_4037 I A C n)) (ec1702_3440_1_4036 I A C n (nat_lit 1) (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4577 I A C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5576 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5689 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5223 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_5064 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5700 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n)) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5648 I A ec_h0 ec_h1 ec_h2 C n H u (@ec1702_3440_1_79 (ec1702_3440_1_3964 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_4143 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_79 (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_3951 I A ec_h0 C n H u) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_91 (ec1702_3440_1_3587 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3587 I A ec_h0 C H u) (ec1702_3440_1_3362 I A C n) (ec1702_3440_1_7 (ec1702_3440_1_3587 I A ec_h0 C H u)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5721 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3247 ec1702_3440_1_3164) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5104 I A ec_h0 C n (ec1702_3440_1_5243 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5722 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3399 I A ec_h0 C n H u) (ec1702_3440_1_362 I A C)) (ec1702_3440_1_4241 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5470 I A ec_h0 C n H u (@ec1702_3440_1_2886 n (ec1702_3440_1_3919 I A ec_h0 C n H u) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_4082 I A ec_h0 C n H u) (ec1702_3440_1_4241 I A ec_h0 C n H u) (ec1702_3440_1_4445 I A C n) (@ec1702_3440_1_39 (ec1702_3440_1_3543 I A ec_h0 C n H u) (ec1702_3440_1_3278 I A ec_h0 C H u) (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_4082 I A ec_h0 C n H u) (@ec1702_3440_1_69 (ec1702_3440_1_3543 I A ec_h0 C n H u) (ec1702_3440_1_2597 I A C) ec1702_3440_1_873 (ec1702_3440_1_3732 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3804 I A ec_h0 C n H u) (@ec1702_3440_1_19 (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_2597 I A C) (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_1225 n) ec1702_3440_1_876 (ec1702_3440_1_4103 I A ec_h0 C H u)) (ec1702_3440_1_28 (ec1702_3440_1_3543 I A ec_h0 C n H u)) (ec1702_3440_1_3819 I A ec_h0 C n H u)) (@ec1702_3440_1_39 (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3020 I A C) (ec1702_3440_1_3602 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3602 I A ec_h0 C H u) (@ec1702_3440_1_69 (ec1702_3440_1_3012 I A ec_h0 C H u) (ec1702_3440_1_2597 I A C) ec1702_3440_1_873 (ec1702_3440_1_3483 I A ec_h0 C H u) ec1702_3440_1_873 (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_4103 I A ec_h0 C H u) (ec1702_3440_1_28 (ec1702_3440_1_3012 I A ec_h0 C H u)) (ec1702_3440_1_3608 I A ec_h0 C H u)) (ec1702_3440_1_3056 I A C) (ec1702_3440_1_3608 I A ec_h0 C H u)) (ec1702_3440_1_4019 I A ec_h0 C H u (ec1702_3440_1_3732 I A ec_h0 C n H u) (ec1702_3440_1_3610 I A ec_h0 C H u))) (@ec1702_3440_1_3566 I A C n (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_3953 I A ec_h0 C n H u) (ec1702_3440_1_3732 I A ec_h0 C n H u) (ec1702_3440_1_4019 I A ec_h0 C H u (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3610 I A ec_h0 C H u))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5727 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_963 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2038 ec1702_3440_1_2829) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4271 I A ec_h0 C n (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_963 I ec_h0) ec1702_3440_1_2038 ec1702_3440_1_2829 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_674 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_3248 I A ec_h0 C) (ec1702_3440_1_4758 I A ec_h0 C n)) (ec1702_3440_1_5456 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5728 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2038 ec1702_3440_1_2829) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5727 I A ec_h0 C n (ec1702_3440_1_1019 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5737 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_2681 I A C n) (ec1702_3440_1_3717 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3717 I A C n)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3493 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_2681 I A C n)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3493 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_2681 I A C n) (ec1702_3440_1_3717 I A C n) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_5700 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5744 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1)) ec1702_3440_1_3328) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3328 Bool.false (nat_lit 1) (ec1702_3440_1_5728 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5755 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3957 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4241 I A ec_h0 C n H u) (ec1702_3440_1_3957 I A C n)) (ec1702_3440_1_4406 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3522 I A ec_h0 C n H u) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4406 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3522 I A ec_h0 C n H u) (ec1702_3440_1_4241 I A ec_h0 C n H u) (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3957 I A C n) (ec1702_3440_1_4406 I A ec_h0 C n H u) (ec1702_3440_1_5722 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5757 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4008 I A C n) (ec1702_3440_1_3957 I A C n)) (ec1702_3440_1_4314 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3143 I A C n) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4314 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5509 I A C n (ec1702_3440_1_4771 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5764 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2938 ec1702_3440_1_3097) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5361 I A ec_h0 C n (ec1702_3440_1_5070 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5785 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3657 ec1702_3440_1_3738) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3657 ec1702_3440_1_3738 Bool.false Bool.false (ec1702_3440_1_5764 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5840 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3143 I A C n) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4314 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5757 I A C n (@ec1702_3440_1_4010 I A C n (ec1702_3440_1_3922 I A C n) (ec1702_3440_1_4297 I A C n) ec1702_3440_1_866 (@ec1702_3440_1_4010 I A C n (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_4249 I A C n) (ec1702_3440_1_2372 n) (@ec1702_3440_1_79 (ec1702_3440_1_3552 I A C n) (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_4024 I A C n) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_3566 I A C n (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3226 I A C n) (ec1702_3440_1_3713 I A C (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3051 I A C))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5854 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1905 ec1702_3440_1_2857) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5056 I A ec_h0 C n (ec1702_3440_1_5498 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5874 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1926 I A C) (ec1702_3440_1_3228 I A C) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4314 I A C n) (ec1702_3440_1_3228 I A C)) (ec1702_3440_1_4368 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3545 I A C n) (ec1702_3440_1_1926 I A C)) (ec1702_3440_1_4368 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3545 I A C n) (ec1702_3440_1_4314 I A C n) (ec1702_3440_1_1926 I A C) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_4368 I A C n) (ec1702_3440_1_5840 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5944 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4241 I A ec_h0 C n H u) (ec1702_3440_1_3957 I A C n)) (ec1702_3440_1_4406 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3522 I A ec_h0 C n H u) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4406 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5755 I A ec_h0 C n H u (ec1702_3440_1_4771 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6007 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4290 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3717 I A C n)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3493 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_2681 I A C n)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5737 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_5018 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6021 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4314 I A C n) (ec1702_3440_1_3228 I A C)) (ec1702_3440_1_4368 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3545 I A C n) (ec1702_3440_1_1926 I A C)) (ec1702_3440_1_4368 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5874 I A C n (ec1702_3440_1_4752 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6032 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3522 I A ec_h0 C n H u) (ec1702_3440_1_2002 I A C n)) (ec1702_3440_1_4406 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5944 I A ec_h0 C n H u (@ec1702_3440_1_4242 I A ec_h0 C n H u (ec1702_3440_1_3922 I A C n) (ec1702_3440_1_4398 I A ec_h0 C n H u) ec1702_3440_1_866 (@ec1702_3440_1_4242 I A ec_h0 C n H u (ec1702_3440_1_3756 I A C n) (ec1702_3440_1_4365 I A ec_h0 C n H u) (ec1702_3440_1_2372 n) (@ec1702_3440_1_4242 I A ec_h0 C n H u (ec1702_3440_1_3019 I A C) (ec1702_3440_1_4291 I A ec_h0 C n H u) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_3953 I A ec_h0 C n H u) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_4086 I A ec_h0 C n H u) (ec1702_3440_1_3732 I A ec_h0 C n H u) (@ec1702_3440_1_79 (ec1702_3440_1_3602 I A ec_h0 C H u) (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3839 I A ec_h0 C H u) (ec1702_3440_1_3364 I A C n) (ec1702_3440_1_3713 I A C (ec1702_3440_1_3483 I A ec_h0 C H u) (ec1702_3440_1_3051 I A C)))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6047 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3493 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_2681 I A C n)) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6007 I A ec_h0 ec_h1 ec_h2 C n H u (@ec1702_3440_1_79 (ec1702_3440_1_4143 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3717 I A C n) (ec1702_3440_1_4317 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_79 (ec1702_3440_1_3951 I A ec_h0 C n H u) (ec1702_3440_1_3717 I A C n) (ec1702_3440_1_4193 I A ec_h0 C n H u) (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u) (@ec1702_3440_1_91 (ec1702_3440_1_3951 I A ec_h0 C n H u) ec1702_3440_1_873 (ec1702_3440_1_3951 I A ec_h0 C n H u) (ec1702_3440_1_3622 I A C n) (ec1702_3440_1_7 (ec1702_3440_1_3951 I A ec_h0 C n H u)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6079 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3545 I A C n) (ec1702_3440_1_1926 I A C)) (ec1702_3440_1_4368 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6021 I A C n (@ec1702_3440_1_79 (ec1702_3440_1_4297 I A C n) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_4359 I A C n) ec1702_3440_1_866 (@ec1702_3440_1_79 (ec1702_3440_1_4249 I A C n) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_4313 I A C n) (ec1702_3440_1_2372 n) (@ec1702_3440_1_79 (ec1702_3440_1_4024 I A C n) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_4140 I A C n) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_3805 I A C n) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_3019 I A C) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3675 I A C) (ec1702_3440_1_3364 I A C n) (@ec1702_3440_1_1101 (ec1702_3440_1_3228 I A C) (ec1702_3440_1_3228 I A C) (ec1702_3440_1_2604 I A C) (ec1702_3440_1_70 (ec1702_3440_1_3228 I A C))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6092 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3243 ec1702_3440_1_3296) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5170 I A ec_h0 C n (ec1702_3440_1_5854 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6103 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_4126 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3803 ec1702_3440_1_4126) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3803 ec1702_3440_1_4126 Bool.true Bool.false (ec1702_3440_1_6092 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6104 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3026 ec1702_3440_1_3356) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5429 I A ec_h0 C n (ec1702_3440_1_5744 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6110 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3776 ec1702_3440_1_3766) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3776 ec1702_3440_1_3766 Bool.false Bool.false (ec1702_3440_1_6104 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6116 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4406 I A ec_h0 C n H u)) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3716 I A ec_h0 C n H u)) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3716 I A ec_h0 C n H u) (ec1702_3440_1_4406 I A ec_h0 C n H u) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4729 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_6032 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6144 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_4368 I A C n)) (ec1702_3440_1_4415 I A C n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3724 I A C n)) (ec1702_3440_1_4415 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @ec1702_3440_1_123 (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3550 I A C n) (ec1702_3440_1_3724 I A C n) (ec1702_3440_1_4368 I A C n) (ec1702_3440_1_4415 I A C n) (ec1702_3440_1_4725 I A C n) (ec1702_3440_1_6079 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6154 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_3716 I A ec_h0 C n H u)) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6116 I A ec_h0 ec_h1 ec_h2 C n H u (@ec1702_3440_1_91 (ec1702_3440_1_3577 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4398 I A ec_h0 C n H u) (ec1702_3440_1_4426 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_866 (@ec1702_3440_1_1101 (ec1702_3440_1_4398 I A ec_h0 C n H u) (ec1702_3440_1_4398 I A ec_h0 C n H u) (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_70 (ec1702_3440_1_4398 I A ec_h0 C n H u))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6157 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3657 ec1702_3440_1_3738) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5785 I A ec_h0 C n (ec1702_3440_1_5553 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6177 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3810 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3810 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_6154 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6193 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3724 I A C n)) (ec1702_3440_1_4415 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6144 I A C n (@ec1702_3440_1_3565 I A C n (ec1702_3440_1_4359 I A C n) (ec1702_3440_1_4411 I A C n) ec1702_3440_1_866 (@ec1702_3440_1_3565 I A C n (ec1702_3440_1_4313 I A C n) (ec1702_3440_1_4392 I A C n) (ec1702_3440_1_2372 n) (@ec1702_3440_1_3565 I A C n (ec1702_3440_1_4140 I A C n) (ec1702_3440_1_4284 I A C n) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_3565 I A C n (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_4159 I A C n) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_1101 (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3362 I A C n) (ec1702_3440_1_70 (ec1702_3440_1_3993 I A C n)))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6208 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_3111 I A ec_h0 C n H u) (ec1702_3440_1_3804 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4415 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u)) (ec1702_3440_1_4453 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3798 I A C n) (ec1702_3440_1_3111 I A ec_h0 C n H u)) (ec1702_3440_1_4453 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_123 (ec1702_3440_1_3798 I A C n) (ec1702_3440_1_4415 I A C n) (ec1702_3440_1_3111 I A ec_h0 C n H u) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4453 I A ec_h0 C n H u) (ec1702_3440_1_6193 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6283 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4415 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u)) (ec1702_3440_1_4453 I A ec_h0 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3798 I A C n) (ec1702_3440_1_3111 I A ec_h0 C n H u)) (ec1702_3440_1_4453 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6208 I A ec_h0 C n H u (ec1702_3440_1_5057 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6300 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3776 ec1702_3440_1_3766) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6110 I A ec_h0 C n (ec1702_3440_1_5721 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6317 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3798 I A C n) (ec1702_3440_1_3111 I A ec_h0 C n H u)) (ec1702_3440_1_4453 I A ec_h0 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6283 I A ec_h0 C n H u (@ec1702_3440_1_79 (ec1702_3440_1_4411 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4443 I A ec_h0 C n H u) ec1702_3440_1_866 (@ec1702_3440_1_79 (ec1702_3440_1_4392 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4437 I A ec_h0 C n H u) (ec1702_3440_1_2372 n) (@ec1702_3440_1_79 (ec1702_3440_1_4284 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4403 I A ec_h0 C n H u) (ec1702_3440_1_3622 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_4159 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4354 I A ec_h0 C n H u) (ec1702_3440_1_3226 I A C n) (@ec1702_3440_1_79 (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3804 I A ec_h0 C n H u) (ec1702_3440_1_4252 I A ec_h0 C n H u) (ec1702_3440_1_3362 I A C n) (@ec1702_3440_1_91 (ec1702_3440_1_3993 I A C n) ec1702_3440_1_873 (ec1702_3440_1_3993 I A C n) (ec1702_3440_1_3732 I A ec_h0 C n H u) (ec1702_3440_1_7 (ec1702_3440_1_3993 I A C n))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6380 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3760 ec1702_3440_1_4096) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6026 I A ec_h0 C n (ec1702_3440_1_6157 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6381 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3869 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4453 I A ec_h0 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2823 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4006 I A ec_h0 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_5268 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_6317 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6390 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_4432 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_4295 ec1702_3440_1_4432) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_4295 ec1702_3440_1_4432 Bool.true Bool.true (ec1702_3440_1_6380 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6400 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_4434 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4395 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3810 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6177 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_6047 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6410 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2823 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4006 I A ec_h0 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6381 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_4954 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6423 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3810 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u)) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6400 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_5192 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6429 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec1702_3440_1_32 (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) ec1702_3440_1_873 (ec1702_3440_1_6423 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6448 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3803 ec1702_3440_1_4126) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6103 I A ec_h0 C n (ec1702_3440_1_6300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6451 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_4441 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_4337 ec1702_3440_1_4441 Bool.true Bool.true (ec1702_3440_1_6448 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6498 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4478 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6429 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_6410 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6512 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6498 I A ec_h0 ec_h1 ec_h2 C n H u (ec1702_3440_1_5689 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6513 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @LE.le.{0} Real ec1702_3440_1_219 ec1702_3440_1_873 ec1702_3440_1_873 → @Eq.{1} Real ec1702_3440_1_1152 ec1702_3440_1_873 → @LE.le.{0} Real ec1702_3440_1_219 (@ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_1152 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real ec1702_3440_1_219 (@ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_873 ec1702_3440_1_873 ec1702_3440_1_1152 (ec1702_3440_1_6512 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6514 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @Eq.{1} Real ec1702_3440_1_1152 ec1702_3440_1_873 → @LE.le.{0} Real ec1702_3440_1_219 (@ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_1152 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6513 I A ec_h0 ec_h1 ec_h2 C n H u (@le_refl.{0} Real ec1702_3440_1_20 ec1702_3440_1_873)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6515 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @LE.le.{0} Real ec1702_3440_1_219 (@ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u)) ec1702_3440_1_1152 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_6514 I A ec_h0 ec_h1 ec_h2 C n H u (@ec1702_3440_1_67 ec1702_3440_1_1152 (@ec1702_3440_1_338 ec1702_3440_1_1152 (nat_lit 0) ec1702_3440_1_401))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6516 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec1702_3440_1_4154 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_4117 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_6515 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6538 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6539 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6540 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6541 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) (ec1702_3440_1_6537 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec1702_3440_1_6537 I A ec_h0 C) (ec1702_3440_1_1420 I A C) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6542 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_6537 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_1492 I A C (ec1702_3440_1_6537 I A ec_h0 C) (ec1702_3440_1_6541 I A ec_h0 C h_1) (ec1702_3440_1_4511 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6543 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_6536 I ec_h0) (ec1702_3440_1_1429 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_6536 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1429 I A C))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_6536 I ec_h0) (ec1702_3440_1_1429 I A C)).2.2.2.2.2.2.2.2.2.2.1 (ec1702_3440_1_1500 I A C (ec1702_3440_1_6537 I A ec_h0 C) (ec1702_3440_1_1142 I A C) (ec1702_3440_1_6541 I A ec_h0 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6544 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) (Nat.add ec1702_3440_1_4295 ec1702_3440_1_4432) (ec1702_3440_1_6390 I A ec_h0 C n (ec1702_3440_1_6073 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6540 I A ec_h0 C n ec1702_3440_1_3783 ec1702_3440_1_3841 Bool.true Bool.false (ec1702_3440_1_6540 I A ec_h0 C n ec1702_3440_1_3444 ec1702_3440_1_2942 Bool.false Bool.true (ec1702_3440_1_6538 I A ec_h0 C n ec1702_3440_1_3413 Bool.false (nat_lit 15) (ec1702_3440_1_5477 I A ec_h0 C n (ec1702_3440_1_6543 I A ec_h0 C h_1))) (ec1702_3440_1_6538 I A ec_h0 C n ec1702_3440_1_2897 Bool.true (nat_lit 15) (ec1702_3440_1_5266 I A ec_h0 C n (ec1702_3440_1_6542 I A ec_h0 ec_h2 C n H h h_1)))) (ec1702_3440_1_5142 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6538 I A ec_h0 C n ec1702_3440_1_3411 Bool.false (nat_lit 15) (ec1702_3440_1_5502 I A ec_h0 C n (ec1702_3440_1_300 (ec1702_3440_1_6536 I ec_h0) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_4652 I ec_h0) (ec1702_3440_1_5434 I A ec_h0 C n (ec1702_3440_1_6451 I A ec_h0 C n (ec1702_3440_1_6061 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6067 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3562 ec1702_3440_1_3049 Bool.false Bool.true (ec1702_3440_1_6539 I A ec_h0 C n ec1702_3440_1_3546 Bool.false (nat_lit 65535) (ec1702_3440_1_5488 I A ec_h0 C n (ec1702_3440_1_6543 I A ec_h0 C h_1))) (ec1702_3440_1_6539 I A ec_h0 C n ec1702_3440_1_3014 Bool.true (nat_lit 65535) (ec1702_3440_1_5325 I A ec_h0 C n (ec1702_3440_1_6542 I A ec_h0 ec_h2 C n H h h_1))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6545 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Classical.byContradiction (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_6544 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6546 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Eq.mpr.{0} (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_2283 I A ec_h0 C) (ec1702_3440_1_1420 I A C))) (ec1702_3440_1_1567 I A C (fun (_a : Nat) ↦ ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_134 _a)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_573 I A ec_h0 ec_h2 C n H h))) (ec1702_3440_1_6545 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6547 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)) → And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @And.intro (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_6546 I A ec_h0 ec_h2 C n H h)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end


