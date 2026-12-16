-- Prove2me | Definitions.hex_f9.hex_55.Def_OAIQ844VE219
-- name    : OAIQ844VE219
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:44:55.037105+00:00
-- url     : https://prove2.me/theorems/f955b7b7-182b-528f-a089-c98c698ee0e6
-- title:
--   Definitions bundle OAIQ844VE219 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 528 declarations of OpenAI's Lean: 234 definitions and 294 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1249`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1441`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1535`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1592`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1679`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1758`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1961`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1966`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1988`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1989`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2055`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2064`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2066`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2094`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2263` and 194 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE204`, `OAIQ844VE205`, `OAIQ844VE206` and `OAIQ844VE210` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE231`, `OAIQ844VE232`, `OAIQ844VE233` and `OAIQ844VE236`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_01.hex_de.Def_OAIQ844VE204
import Definitions.hex_92.hex_c5.Def_OAIQ844VE205
import Definitions.hex_40.hex_9d.Def_OAIQ844VE206
import Definitions.hex_77.hex_a1.Def_OAIQ844VE210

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
@[reducible] noncomputable def ec1702_3440_1_1243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1168

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1249 :
    Nat :=
  ec1702_3440_1_1243 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1336 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1385 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1441 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_378

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1517 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_583

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1535 :
    Nat :=
  Nat.mul (nat_lit 2) ec1702_3440_1_1441

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1592 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_743

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1679 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1758 :
    Nat :=
  ec1702_3440_1_1243 ec1702_3440_1_1077

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1961 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1966 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1988 :
    Nat :=
  ec1702_3440_1_1966 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1989 :
    Nat :=
  ec1702_3440_1_1961 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2005 :
    Nat :=
  Nat.add ec1702_3440_1_1249 ec1702_3440_1_1336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2033 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2036 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2044 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2055 :
    Nat :=
  ec1702_3440_1_2036 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2064 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1989

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2066 :
    Nat :=
  ec1702_3440_1_2033 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2068 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2094 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_202

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2105 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_202

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2110 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec1702_3440_1_2066

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2113 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_2066

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2119 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2128 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2130 :
    Nat :=
  ec1702_3440_1_47 ec1702_3440_1_2064

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2138 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2149 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2094

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2156 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2183 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2205 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2217 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2170877)) ec1702_3440_1_2113

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2235 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_604

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2236 :
    Nat :=
  Nat.mul (nat_lit 2) ec1702_3440_1_2138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2237 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2243 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2205

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2263 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_604

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2265 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2267 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_2156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2269 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2289 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2296 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_593

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2304 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_2265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2307 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2315 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2320 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_593

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2343 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2358 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2359 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_919

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2367 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_919

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2390 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1058

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2398 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_943

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2400 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_943

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2409 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1058

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2490 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2493 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2503 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2510 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2545 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2549 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2564 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2574 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2606 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2545

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2607 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2614 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1270

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2616 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1270

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2625 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2645 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_2574

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2667 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2614

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2678 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1375

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2686 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2690 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2691 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_2616

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2704 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1398

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2722 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1439

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2729 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1439

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2742 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1474

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2752 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1516

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2765 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1474

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2769 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1516

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2794 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2797 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1515

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2803 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2805 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1515

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2807 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2769

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2828 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2833 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1613

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2835 :
    Nat :=
  Nat.mul (nat_lit 65536) ec1702_3440_1_2797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2843 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1613

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2845 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2859 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1759

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2862 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1759

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2877 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2879 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2880 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2900 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1755

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2902 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1755

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2908 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1820

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2911 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1820

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2921 :
    Nat :=
  ec1702_3440_1_1966 ec1702_3440_1_1852

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2923 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1778

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2927 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1778

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2931 :
    Nat :=
  ec1702_3440_1_1961 ec1702_3440_1_1852

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2943 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2945 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2962 :
    Nat :=
  ec1702_3440_1_2036 ec1702_3440_1_1955

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2964 :
    Nat :=
  ec1702_3440_1_2033 ec1702_3440_1_1955

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3060 :
    Nat :=
  Nat.add ec1702_3440_1_1988 ec1702_3440_1_2138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3102 :
    Nat :=
  ec1702_3440_1_47 ec1702_3440_1_3060

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3117 :
    Nat :=
  Nat.add ec1702_3440_1_2055 ec1702_3440_1_2269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3219455)) ec1702_3440_1_3117

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3159 :
    Nat :=
  Nat.add ec1702_3440_1_2267 ec1702_3440_1_2149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14)) ec1702_3440_1_3159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3206 :
    Nat :=
  Nat.add ec1702_3440_1_2315 ec1702_3440_1_2235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3208 :
    Nat :=
  Nat.add ec1702_3440_1_2304 ec1702_3440_1_2243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3244 :
    Nat :=
  ec1702_3440_1_10 ec1702_3440_1_3208

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3282 :
    Nat :=
  Nat.add ec1702_3440_1_2545 ec1702_3440_1_2237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3291 :
    Nat :=
  Nat.add ec1702_3440_1_2263 ec1702_3440_1_2607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3292 :
    Nat :=
  Nat.add ec1702_3440_1_2704 ec1702_3440_1_2110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3315 :
    Nat :=
  Nat.add ec1702_3440_1_2068 ec1702_3440_1_2803

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3319 :
    Nat :=
  Nat.add ec1702_3440_1_2614 ec1702_3440_1_2307

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3321 :
    Nat :=
  Nat.add ec1702_3440_1_2289 ec1702_3440_1_2606

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3327 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3330 :
    Nat :=
  Nat.add ec1702_3440_1_2807 ec1702_3440_1_2105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3331 :
    Nat :=
  Nat.add ec1702_3440_1_2156 ec1702_3440_1_2752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3333 :
    Nat :=
  Nat.add ec1702_3440_1_2320 ec1702_3440_1_2667

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3340 :
    Nat :=
  ec1702_3440_1_156 ec1702_3440_1_3315

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3344 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3321

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3348 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1794 ec1702_3440_1_120 ec1702_3440_1_548 :=
  ec1702_3440_1_314 ec1702_3440_1_1794 ec1702_3440_1_120 ec1702_3440_1_1342 ec1702_3440_1_548 ec1702_3440_1_2020

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3350 :
    Nat :=
  Nat.add ec1702_3440_1_2359 ec1702_3440_1_2678

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3354 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3333

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3357 :
    Nat :=
  ec1702_3440_1_156 ec1702_3440_1_3331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3360 :
    Nat :=
  Nat.add ec1702_3440_1_2119 ec1702_3440_1_2877

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3366 :
    Nat :=
  Nat.add ec1702_3440_1_2645 ec1702_3440_1_2510

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3373 :
    Nat :=
  Nat.add ec1702_3440_1_2880 ec1702_3440_1_2183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3374 :
    Nat :=
  Nat.add ec1702_3440_1_2691 ec1702_3440_1_2493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3377 :
    Nat :=
  Nat.add ec1702_3440_1_2265 ec1702_3440_1_2833

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3379 :
    Nat :=
  Nat.add ec1702_3440_1_2625 ec1702_3440_1_2545

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3380 :
    Nat :=
  Nat.add ec1702_3440_1_2805 ec1702_3440_1_2296

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3382 :
    Nat :=
  Nat.add ec1702_3440_1_2343 ec1702_3440_1_2742

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3385 :
    Nat :=
  ec1702_3440_1_111 ec1702_3440_1_3360

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3388 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3366

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3397 :
    Nat :=
  Nat.add ec1702_3440_1_2859 ec1702_3440_1_2237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3403 :
    Nat :=
  ec1702_3440_1_10 ec1702_3440_1_3379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3404 :
    Nat :=
  ec1702_3440_1_111 ec1702_3440_1_3377

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3405 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3409 :
    Nat :=
  Nat.add ec1702_3440_1_2911 ec1702_3440_1_2237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3412 :
    Nat :=
  Nat.add ec1702_3440_1_2690 ec1702_3440_1_2614

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3431 :
    Nat :=
  Nat.add ec1702_3440_1_2765 ec1702_3440_1_2564

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3438 :
    Nat :=
  Nat.add ec1702_3440_1_2931 ec1702_3440_1_2237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3443 :
    Nat :=
  ec1702_3440_1_111 ec1702_3440_1_3412

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3451 :
    Nat :=
  Nat.add ec1702_3440_1_2490 ec1702_3440_1_2828

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3456 :
    Nat :=
  Nat.add ec1702_3440_1_2923 ec1702_3440_1_2307

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3469 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3474 :
    Nat :=
  Nat.add ec1702_3440_1_2945 ec1702_3440_1_2307

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3476 :
    Nat :=
  Nat.add ec1702_3440_1_2794 ec1702_3440_1_2607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3480 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3451

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3489 :
    Nat :=
  Nat.add ec1702_3440_1_2964 ec1702_3440_1_2307

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3490 :
    Nat :=
  Nat.add ec1702_3440_1_2921 ec1702_3440_1_2390

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3491 :
    Nat :=
  Nat.add ec1702_3440_1_2503 ec1702_3440_1_2900

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3495 :
    Nat :=
  ec1702_3440_1_156 ec1702_3440_1_3476

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3504 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3490

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3506 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3491

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3508 :
    Nat :=
  Nat.add ec1702_3440_1_2962 ec1702_3440_1_2400

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3510 :
    Nat :=
  Nat.add ec1702_3440_1_2879 ec1702_3440_1_2686

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3533 :
    Nat :=
  ec1702_3440_1_111 ec1702_3440_1_3510

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3534 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3567 :
    Nat :=
  Nat.add ec1702_3440_1_3201 ec1702_3440_1_2130

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3607 :
    Nat :=
  Nat.add ec1702_3440_1_3330 ec1702_3440_1_2044

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3625 :
    Nat :=
  ec1702_3440_1_156 ec1702_3440_1_3607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3626 :
    Nat :=
  Nat.add ec1702_3440_1_2367 ec1702_3440_1_3282

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3639 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3626

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3641 :
    Nat :=
  Nat.add ec1702_3440_1_2358 ec1702_3440_1_3319

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3642 :
    Nat :=
  Nat.add ec1702_3440_1_3373 ec1702_3440_1_2128

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3643 :
    Nat :=
  Nat.add ec1702_3440_1_2729 ec1702_3440_1_3206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3651 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3641

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3652 :
    Nat :=
  ec1702_3440_1_111 ec1702_3440_1_3642

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3653 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3665 :
    Nat :=
  Nat.add ec1702_3440_1_2409 ec1702_3440_1_3350

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3676 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3665

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3686 :
    Nat :=
  Nat.add ec1702_3440_1_2398 ec1702_3440_1_3382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3691 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3686

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3695 :
    Nat :=
  Nat.add ec1702_3440_1_2549 ec1702_3440_1_3380

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3705 :
    Nat :=
  Nat.add ec1702_3440_1_2835 ec1702_3440_1_3292

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3707 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3695

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3740 :
    Nat :=
  Nat.add ec1702_3440_1_2845 ec1702_3440_1_3397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3752 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3753 :
    Nat :=
  Nat.add ec1702_3440_1_2862 ec1702_3440_1_3409

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3765 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3753

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3767 :
    Nat :=
  Nat.add ec1702_3440_1_2908 ec1702_3440_1_3438

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3775 :
    Nat :=
  Nat.add ec1702_3440_1_2902 ec1702_3440_1_3456

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3780 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3767

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3784 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3775

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3789 :
    Nat :=
  Nat.add ec1702_3440_1_2927 ec1702_3440_1_3474

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3794 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3789

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3797 :
    Nat :=
  Nat.add ec1702_3440_1_2943 ec1702_3440_1_3489

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3801 :
    Nat :=
  Nat.add ec1702_3440_1_3102 ec1702_3440_1_3388

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3802 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3818 :
    Nat :=
  Nat.add ec1702_3440_1_3651 ec1702_3440_1_2217

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3874 :
    Nat :=
  Nat.add ec1702_3440_1_3405 ec1702_3440_1_3354

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3877 :
    Nat :=
  Nat.add ec1702_3440_1_3244 ec1702_3440_1_3533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3890 :
    Nat :=
  Nat.add ec1702_3440_1_3344 ec1702_3440_1_3504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3895 :
    Nat :=
  Nat.add ec1702_3440_1_3495 ec1702_3440_1_3403

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3917 :
    Nat :=
  Nat.add ec1702_3440_1_3443 ec1702_3440_1_3506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3927 :
    Nat :=
  Nat.add ec1702_3440_1_3534 ec1702_3440_1_3469

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3939 :
    Nat :=
  Nat.add ec1702_3440_1_3340 ec1702_3440_1_3625

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3958 :
    Nat :=
  Nat.add ec1702_3440_1_3385 ec1702_3440_1_3652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4030 :
    Nat :=
  Nat.add ec1702_3440_1_3639 ec1702_3440_1_3653

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4040 :
    Nat :=
  Nat.add ec1702_3440_1_3148 ec1702_3440_1_3874

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4088 :
    Nat :=
  Nat.add ec1702_3440_1_3567 ec1702_3440_1_3801

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4094 :
    Nat :=
  Nat.add ec1702_3440_1_3707 ec1702_3440_1_3691

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4105 :
    Nat :=
  Nat.add ec1702_3440_1_3676 ec1702_3440_1_3752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4118 :
    Nat :=
  Nat.add ec1702_3440_1_3357 ec1702_3440_1_3939

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4125 :
    Nat :=
  Nat.add ec1702_3440_1_3765 ec1702_3440_1_3780

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4135 :
    Nat :=
  Nat.add ec1702_3440_1_3404 ec1702_3440_1_3958

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4144 :
    Nat :=
  Nat.add ec1702_3440_1_3794 ec1702_3440_1_3802

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4167 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1168 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4169 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4177 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4178 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1168 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4180 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4168 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4181 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4168 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4183 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4168 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4184 :
    Nat :=
  Nat.add ec1702_3440_1_3705 ec1702_3440_1_3917

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4250 :
    Nat :=
  Nat.add ec1702_3440_1_3480 ec1702_3440_1_4105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4258 :
    Nat :=
  Nat.add ec1702_3440_1_3327 ec1702_3440_1_4125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4282 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) ec1702_3440_1_86 ec1702_3440_1_833 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3168 I A C ec1702_3440_1_86 ec1702_3440_1_493 ec1702_3440_1_833 (ec1702_3440_1_4145 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4287 :
    Nat :=
  Nat.add ec1702_3440_1_3818 ec1702_3440_1_4040

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4340 :
    Nat :=
  Nat.add ec1702_3440_1_3784 ec1702_3440_1_4144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4355 :
    Nat :=
  Nat.add ec1702_3440_1_3890 ec1702_3440_1_4118

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4356 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_527 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3169 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10732)) (ec1702_3440_1_4282 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4369 :
    Nat :=
  Nat.add ec1702_3440_1_3927 ec1702_3440_1_4135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4372 :
    Nat :=
  Nat.add ec1702_3440_1_3877 ec1702_3440_1_4184

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4380 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4385 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4405 :
    Nat :=
  Nat.add ec1702_3440_1_3895 ec1702_3440_1_4250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4423 :
    Nat :=
  Nat.add ec1702_3440_1_4030 ec1702_3440_1_4258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4446 :
    Nat :=
  Nat.add ec1702_3440_1_4094 ec1702_3440_1_4340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4450 :
    Nat :=
  Nat.add ec1702_3440_1_4088 ec1702_3440_1_4355

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4519 :
    Nat :=
  Nat.add ec1702_3440_1_4287 ec1702_3440_1_4369

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4526 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_1077 (ec1702_3440_1_4052 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_1077 (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_4052 I A ec_h0 C) (ec1702_3440_1_4169 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4531 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2961 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3039 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_3039 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_3001 I A ec_h0 C) (ec1702_3440_1_3039 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec1702_3440_1_3001 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_3001 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec1702_3440_1_1156 I A C) (ec1702_3440_1_2414 I A ec_h0 C)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2542 I A ec_h0 C) (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_3001 I A ec_h0 C) (ec1702_3440_1_3039 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3001 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3039 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec1702_3440_1_1525 I ec_h0) (ec1702_3440_1_1329 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4579 :
    Nat :=
  Nat.add ec1702_3440_1_4405 ec1702_3440_1_4423

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4582 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4583 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4584 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4586 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4587 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4588 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4589 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4590 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4591 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4592 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4593 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4594 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4595 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4596 :
    Nat :=
  Nat.add ec1702_3440_1_4372 ec1702_3440_1_4446

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4602 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_2138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec1702_3440_1_1342) (Nat.mul n_1 ec1702_3440_1_2138) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4588 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2138

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4604 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4605 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4607 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4611 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4612 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4613 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4614 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4616 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4617 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4618 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4619 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4620 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4624 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_2066 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec1702_3440_1_306) (Nat.mul n_1 ec1702_3440_1_2066) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4613 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_2066

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4645 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_1015 (ec1702_3440_1_4004 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_1015 (ec1702_3440_1_1412 I A C) (ec1702_3440_1_4004 I A ec_h0 C) (ec1702_3440_1_4526 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4670 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_743 (ec1702_3440_1_3868 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_743 (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3868 I A ec_h0 C) (ec1702_3440_1_4645 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4686 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_583 (ec1702_3440_1_3768 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_583 (ec1702_3440_1_1429 I A C) (ec1702_3440_1_3768 I A ec_h0 C) (ec1702_3440_1_4670 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4698 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_378 (ec1702_3440_1_3599 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_378 (ec1702_3440_1_1880 I A ec_h0 C) (ec1702_3440_1_3599 I A ec_h0 C) (ec1702_3440_1_4686 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4702 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_295 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1359 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_230 n (ec1702_3440_1_1503 n (ec1702_3440_1_1554 (ec1702_3440_1_526 ec1702_3440_1_1622 (ec1702_3440_1_1145 ec1702_3440_1_2316) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_165 (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec1702_3440_1_1902) (ec1702_3440_1_1912 (nat_lit 1) ec1702_3440_1_165 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec1702_3440_1_3597) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_1921 ec1702_3440_1_1115 ec1702_3440_1_2316 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec1702_3440_1_1902 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_167 (nat_lit 0) ec1702_3440_1_933 ec1702_3440_1_1929 (ec1702_3440_1_1888 ec1702_3440_1_214 ec1702_3440_1_167 ec1702_3440_1_1239 ec1702_3440_1_1892) ec1702_3440_1_3557) (ec1702_3440_1_1921 ec1702_3440_1_981 ec1702_3440_1_1850 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_1902 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 (nat_lit 0) ec1702_3440_1_816 ec1702_3440_1_1929 (ec1702_3440_1_1888 ec1702_3440_1_96 ec1702_3440_1_182 ec1702_3440_1_581 ec1702_3440_1_3231) (ec1702_3440_1_293 (ec1702_3440_1_368 ec1702_3440_1_1794 (Nat.add ec1702_3440_1_1039 ec1702_3440_1_1323) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 (nat_lit 0) ec1702_3440_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec1702_3440_1_2012) (ec1702_3440_1_2028 (nat_lit 1) ec1702_3440_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec1702_3440_1_3348) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2012 ec1702_3440_1_1039 ec1702_3440_1_1323 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2012 ec1702_3440_1_691 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec1702_3440_1_2012 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1342 (nat_lit 0) ec1702_3440_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec1702_3440_1_2012) (ec1702_3440_1_2016 ec1702_3440_1_120 ec1702_3440_1_1342 ec1702_3440_1_548 ec1702_3440_1_2020) ec1702_3440_1_3078)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2012 ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_860 ec1702_3440_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2012 ec1702_3440_1_1342 ec1702_3440_1_563 (nat_lit 594) (ec1702_3440_1_2028 ec1702_3440_1_120 ec1702_3440_1_1342 ec1702_3440_1_548 ec1702_3440_1_2020)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec1702_3440_1_2012 ec1702_3440_1_182 ec1702_3440_1_391 (nat_lit 256) (ec1702_3440_1_2016 (nat_lit 1) ec1702_3440_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec1702_3440_1_3348)) ec1702_3440_1_899))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_1902 ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_1544 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec1702_3440_1_1902 ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_1051 ec1702_3440_1_683 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_1902 ec1702_3440_1_167 ec1702_3440_1_989 (nat_lit 1) (ec1702_3440_1_1912 ec1702_3440_1_214 ec1702_3440_1_167 ec1702_3440_1_1239 ec1702_3440_1_1892)) (ec1702_3440_1_1912 ec1702_3440_1_96 ec1702_3440_1_182 ec1702_3440_1_581 ec1702_3440_1_3231)) (ec1702_3440_1_1888 (nat_lit 1) ec1702_3440_1_165 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec1702_3440_1_3597) ec1702_3440_1_892)))) ec1702_3440_1_2333) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4707 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_241 (ec1702_3440_1_3171 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_241 (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_3171 I A ec_h0 C) (ec1702_3440_1_4698 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4710 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1852 (ec1702_3440_1_4569 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1852 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4569 I A ec_h0 C n) (ec1702_3440_1_4586 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4714 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1955 (ec1702_3440_1_4578 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1955 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4578 I A ec_h0 C n) (ec1702_3440_1_4605 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4715 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_109 (ec1702_3440_1_2082 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4177 I A ec_h0 C ec1702_3440_1_109 (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2082 I A C) (ec1702_3440_1_4707 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4755 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1820 (ec1702_3440_1_4518 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1820 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4518 I A ec_h0 C n) (ec1702_3440_1_4710 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4761 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1843 (ec1702_3440_1_4532 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1843 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4532 I A ec_h0 C n) (ec1702_3440_1_4714 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4801 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2911 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2911 ec1702_3440_1_2237 (ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1820 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4518 I A ec_h0 C n) (ec1702_3440_1_4710 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4811 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) ec1702_3440_1_3438 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2908 ec1702_3440_1_3438) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) ec1702_3440_1_2908 ec1702_3440_1_3438 (ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1820 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4518 I A ec_h0 C n) (ec1702_3440_1_4710 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4852 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2945 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2945 ec1702_3440_1_2307 (ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1843 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4532 I A ec_h0 C n) (ec1702_3440_1_4714 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4858 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3944 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1759) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1759 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4435 I A ec_h0 C n) (ec1702_3440_1_4755 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4859 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1759 (ec1702_3440_1_4435 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1759 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4435 I A ec_h0 C n) (ec1702_3440_1_4755 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4860 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_3944 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1759) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1759 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4435 I A ec_h0 C n) (ec1702_3440_1_4755 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4863 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) ec1702_3440_1_3489 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2943 ec1702_3440_1_3489) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) ec1702_3440_1_2943 ec1702_3440_1_3489 (ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1843 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4532 I A ec_h0 C n) (ec1702_3440_1_4714 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4880 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2450 n) (Nat.add ec1702_3440_1_1605 ec1702_3440_1_1498) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2450 n) ec1702_3440_1_1605 ec1702_3440_1_1498 Bool.false Bool.false (ec1702_3440_1_2482 n ec1702_3440_1_418 ec1702_3440_1_1378 ec1702_3440_1_929 ec1702_3440_1_1068 (ec1702_3440_1_2489 n ec1702_3440_1_306 ec1702_3440_1_819 (nat_lit 425) (ec1702_3440_1_2461 n ec1702_3440_1_90 ec1702_3440_1_306 (ec1702_3440_1_455 n) (ec1702_3440_1_3601 n))) (ec1702_3440_1_2479 n ec1702_3440_1_1332 ec1702_3440_1_983 (nat_lit 128) (ec1702_3440_1_2447 n ec1702_3440_1_259 ec1702_3440_1_1332 (ec1702_3440_1_1277 n) (ec1702_3440_1_2451 n))) (ec1702_3440_1_561 ec1702_3440_1_2228 ec1702_3440_1_2374 ec1702_3440_1_418 ec1702_3440_1_1378 ec1702_3440_1_773 ec1702_3440_1_1112 (ec1702_3440_1_2528 ec1702_3440_1_306 ec1702_3440_1_523 (nat_lit 425) (ec1702_3440_1_2483 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec1702_3440_1_3855)) (ec1702_3440_1_2526 ec1702_3440_1_1332 ec1702_3440_1_942 (nat_lit 128) (ec1702_3440_1_2521 ec1702_3440_1_259 ec1702_3440_1_1332 ec1702_3440_1_1294 ec1702_3440_1_2512)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2518 ec1702_3440_1_1482 ec1702_3440_1_1575 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2518 ec1702_3440_1_418 ec1702_3440_1_297 ec1702_3440_1_704 ec1702_3440_1_985 (ec1702_3440_1_2526 ec1702_3440_1_306 ec1702_3440_1_623 (nat_lit 425) (ec1702_3440_1_2521 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec1702_3440_1_3855)) (ec1702_3440_1_2528 ec1702_3440_1_165 ec1702_3440_1_699 (nat_lit 128) (ec1702_3440_1_2483 ec1702_3440_1_90 ec1702_3440_1_165 ec1702_3440_1_720 ec1702_3440_1_3617)) (ec1702_3440_1_769 ec1702_3440_1_2089 (Nat.add ec1702_3440_1_1717 ec1702_3440_1_3009) ec1702_3440_1_418 ec1702_3440_1_297 ec1702_3440_1_905 ec1702_3440_1_1049 (ec1702_3440_1_2431 ec1702_3440_1_306 ec1702_3440_1_711 (nat_lit 425) (ec1702_3440_1_2388 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec1702_3440_1_3998)) (ec1702_3440_1_2442 ec1702_3440_1_165 ec1702_3440_1_940 (nat_lit 128) (ec1702_3440_1_2386 ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829 ec1702_3440_1_3864)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_2441 ec1702_3440_1_1717 ec1702_3440_1_3009 Bool.false Bool.false (ec1702_3440_1_2446 ec1702_3440_1_1589 Bool.false (nat_lit 127) (ec1702_3440_1_2427 ec1702_3440_1_306 ec1702_3440_1_167 ec1702_3440_1_718 ec1702_3440_1_1192 ec1702_3440_1_4099 (ec1702_3440_1_2388 ec1702_3440_1_332 ec1702_3440_1_167 ec1702_3440_1_1658 ec1702_3440_1_2394) ec1702_3440_1_3367)) (ec1702_3440_1_2441 ec1702_3440_1_1684 ec1702_3440_1_2336 Bool.false Bool.false (ec1702_3440_1_2427 ec1702_3440_1_441 ec1702_3440_1_289 ec1702_3440_1_931 ec1702_3440_1_1204 (ec1702_3440_1_2442 ec1702_3440_1_306 ec1702_3440_1_718 (nat_lit 297) ec1702_3440_1_4099) (ec1702_3440_1_2431 ec1702_3440_1_182 ec1702_3440_1_1122 (nat_lit 128) (ec1702_3440_1_2388 ec1702_3440_1_245 ec1702_3440_1_182 ec1702_3440_1_1301 ec1702_3440_1_3576)) (ec1702_3440_1_601 ec1702_3440_1_2221 (Nat.add ec1702_3440_1_1505 ec1702_3440_1_1621) ec1702_3440_1_441 ec1702_3440_1_289 ec1702_3440_1_785 (Nat.mul (nat_lit 128) ec1702_3440_1_771) (ec1702_3440_1_2533 ec1702_3440_1_306 ec1702_3440_1_626 (nat_lit 297) (ec1702_3440_1_2508 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec1702_3440_1_3858)) (ec1702_3440_1_2525 ec1702_3440_1_182 ec1702_3440_1_771 (nat_lit 128) (ec1702_3440_1_2486 ec1702_3440_1_74 ec1702_3440_1_182 ec1702_3440_1_795 ec1702_3440_1_3613)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2504 ec1702_3440_1_1505 ec1702_3440_1_1621 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2504 ec1702_3440_1_1396 Bool.false (nat_lit 593) (ec1702_3440_1_2540 ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_498 ec1702_3440_1_978 (ec1702_3440_1_2486 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec1702_3440_1_3858) (ec1702_3440_1_2508 ec1702_3440_1_229 ec1702_3440_1_1342 ec1702_3440_1_1299 ec1702_3440_1_2511) ec1702_3440_1_2599)) (ec1702_3440_1_2540 ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1054 ec1702_3440_1_1018 (ec1702_3440_1_2525 ec1702_3440_1_1342 ec1702_3440_1_1005 (nat_lit 594) (ec1702_3440_1_2486 ec1702_3440_1_229 ec1702_3440_1_1342 ec1702_3440_1_1299 ec1702_3440_1_2511)) (ec1702_3440_1_2533 ec1702_3440_1_182 ec1702_3440_1_777 (nat_lit 256) (ec1702_3440_1_2508 ec1702_3440_1_74 ec1702_3440_1_182 ec1702_3440_1_795 ec1702_3440_1_3613)) ec1702_3440_1_899)))) (ec1702_3440_1_2446 ec1702_3440_1_2244 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_2380 ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_1793 ec1702_3440_1_987 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec1702_3440_1_2380 ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_1282 ec1702_3440_1_1102 (ec1702_3440_1_2442 ec1702_3440_1_167 ec1702_3440_1_1212 (nat_lit 1) (ec1702_3440_1_2386 ec1702_3440_1_332 ec1702_3440_1_167 ec1702_3440_1_1658 ec1702_3440_1_2394)) (ec1702_3440_1_2386 ec1702_3440_1_245 ec1702_3440_1_182 ec1702_3440_1_1301 ec1702_3440_1_3576)) (ec1702_3440_1_2388 ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829 ec1702_3440_1_3864) ec1702_3440_1_892)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2518 ec1702_3440_1_1490 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_2518 ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_819 ec1702_3440_1_983 (ec1702_3440_1_2521 ec1702_3440_1_90 ec1702_3440_1_165 ec1702_3440_1_720 ec1702_3440_1_3617) (ec1702_3440_1_2483 ec1702_3440_1_259 ec1702_3440_1_1332 ec1702_3440_1_1294 ec1702_3440_1_2512) ec1702_3440_1_1508))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2450 n) ec1702_3440_1_1403 Bool.false (nat_lit 127) (ec1702_3440_1_2482 n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_942 ec1702_3440_1_523 (ec1702_3440_1_2461 n ec1702_3440_1_259 ec1702_3440_1_1332 (ec1702_3440_1_1277 n) (ec1702_3440_1_2451 n)) (ec1702_3440_1_2447 n (nat_lit 1) (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3836 n)) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4912 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1953 I A C) (ec1702_3440_1_2272 I A ec_h0 C)) (Nat.add ec1702_3440_1_1249 ec1702_3440_1_1336) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4168 I A ec_h0 C) (ec1702_3440_1_1953 I A C) (ec1702_3440_1_2272 I A ec_h0 C) ec1702_3440_1_1249 ec1702_3440_1_1336 (ec1702_3440_1_4167 I A ec_h0 C (nat_lit 1) (ec1702_3440_1_1953 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec1702_3440_1_4715 I A ec_h0 C)) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_109 (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2082 I A C) (ec1702_3440_1_4707 I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4918 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_3944 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1778) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1778 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4457 I A ec_h0 C n) (ec1702_3440_1_4761 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4919 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3944 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1778) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1778 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4457 I A ec_h0 C n) (ec1702_3440_1_4761 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4920 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1778 (ec1702_3440_1_4457 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1778 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4457 I A ec_h0 C n) (ec1702_3440_1_4761 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4934 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_418 (ec1702_3440_1_272 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_561 (ec1702_3440_1_2200 n) ec1702_3440_1_2454 ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_998 ec1702_3440_1_692 (ec1702_3440_1_2479 n ec1702_3440_1_306 ec1702_3440_1_699 (nat_lit 425) (ec1702_3440_1_2447 n ec1702_3440_1_90 ec1702_3440_1_306 (ec1702_3440_1_455 n) (ec1702_3440_1_3601 n))) (ec1702_3440_1_2489 n (ec1702_3440_1_60 n) ec1702_3440_1_623 (nat_lit 128) (ec1702_3440_1_2461 n (nat_lit 1) (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3836 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_4880 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4961 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2085 I A C n) (Nat.add ec1702_3440_1_704 ec1702_3440_1_985) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2118 I A C n ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_704 ec1702_3440_1_985 (ec1702_3440_1_2097 I A C n ec1702_3440_1_306 ec1702_3440_1_623 (nat_lit 425) (ec1702_3440_1_2088 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3698 I A C n))) (ec1702_3440_1_2124 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_699 (nat_lit 128) (ec1702_3440_1_2084 I A C n ec1702_3440_1_90 (ec1702_3440_1_60 n) ec1702_3440_1_720 (ec1702_3440_1_3378 I A C n))) (ec1702_3440_1_4934 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4968 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2085 I A C n) ec1702_3440_1_1575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2085 I A C n) (Nat.add ec1702_3440_1_1482 ec1702_3440_1_1575) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2085 I A C n) ec1702_3440_1_1482 ec1702_3440_1_1575 Bool.false Bool.false (ec1702_3440_1_4961 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4986 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2859 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2859 ec1702_3440_1_2237 (ec1702_3440_1_4860 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5002 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) ec1702_3440_1_3409 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2862 ec1702_3440_1_3409) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) ec1702_3440_1_2862 ec1702_3440_1_3409 (ec1702_3440_1_4858 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5008 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3961 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1674) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1674 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4316 I A ec_h0 C n) (ec1702_3440_1_4859 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5009 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1674 (ec1702_3440_1_4316 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1674 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4316 I A ec_h0 C n) (ec1702_3440_1_4859 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5010 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_3961 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1674) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1674 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4316 I A ec_h0 C n) (ec1702_3440_1_4859 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5039 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2923 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2923 ec1702_3440_1_2307 (ec1702_3440_1_4918 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5051 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) ec1702_3440_1_3474 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2927 ec1702_3440_1_3474) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) ec1702_3440_1_2927 ec1702_3440_1_3474 (ec1702_3440_1_4919 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5054 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2085 I A C n) (Nat.add ec1702_3440_1_1482 ec1702_3440_1_1575) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4968 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2085 I A C n) ec1702_3440_1_1490 Bool.false (nat_lit 127) (ec1702_3440_1_2118 I A C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_819 ec1702_3440_1_983 (ec1702_3440_1_2088 I A C n ec1702_3440_1_90 (ec1702_3440_1_60 n) ec1702_3440_1_720 (ec1702_3440_1_3378 I A C n)) (ec1702_3440_1_2084 I A C n ec1702_3440_1_259 (ec1702_3440_1_502 I A C) (ec1702_3440_1_1256 n) (ec1702_3440_1_2087 I A C n)) (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5065 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_3961 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1755) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1755 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4389 I A ec_h0 C n) (ec1702_3440_1_4920 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5066 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3961 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1755) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1755 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4389 I A ec_h0 C n) (ec1702_3440_1_4920 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5067 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1755 (ec1702_3440_1_4389 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1755 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4389 I A ec_h0 C n) (ec1702_3440_1_4920 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5085 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_418 (ec1702_3440_1_745 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_561 (ec1702_3440_1_1830 I A C n) ec1702_3440_1_2374 ec1702_3440_1_418 (ec1702_3440_1_745 I A C) ec1702_3440_1_773 ec1702_3440_1_1112 (ec1702_3440_1_2124 I A C n ec1702_3440_1_306 ec1702_3440_1_523 (nat_lit 425) (ec1702_3440_1_2084 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3698 I A C n))) (ec1702_3440_1_2097 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_942 (nat_lit 128) (ec1702_3440_1_2088 I A C n ec1702_3440_1_259 (ec1702_3440_1_502 I A C) (ec1702_3440_1_1256 n) (ec1702_3440_1_2087 I A C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5054 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5125 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1597 (ec1702_3440_1_4281 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1597 ec1702_3440_1_1332 (ec1702_3440_1_4281 I A ec_h0 C n) (ec1702_3440_1_5009 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5126 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1597) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1597 ec1702_3440_1_1332 (ec1702_3440_1_4281 I A ec_h0 C n) (ec1702_3440_1_5009 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5135 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) (Nat.add ec1702_3440_1_837 ec1702_3440_1_1064) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2763 I A C) ec1702_3440_1_418 (ec1702_3440_1_745 I A C) ec1702_3440_1_837 ec1702_3440_1_1064 (ec1702_3440_1_2792 I A C ec1702_3440_1_306 ec1702_3440_1_566 (nat_lit 425) (ec1702_3440_1_2754 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) (ec1702_3440_1_3968 I A C))) (ec1702_3440_1_2790 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_927 (nat_lit 128) (ec1702_3440_1_2764 I A C ec1702_3440_1_217 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2022 I A C) (ec1702_3440_1_2755 I A C))) (ec1702_3440_1_5085 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5144 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) (Nat.mul (Nat.succ (nat_lit 2)) ec1702_3440_1_1532) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2782 I A C ec1702_3440_1_1532 Bool.false (nat_lit 2) (ec1702_3440_1_5135 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5147 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_3397 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2845 ec1702_3440_1_3397) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_2845 ec1702_3440_1_3397 (ec1702_3440_1_5008 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5154 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) ec1702_3440_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) (Nat.add ec1702_3440_1_1655 ec1702_3440_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2763 I A C) ec1702_3440_1_1655 ec1702_3440_1_1633 Bool.false Bool.false (ec1702_3440_1_5144 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5197 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) (Nat.add ec1702_3440_1_1655 ec1702_3440_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5154 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2782 I A C ec1702_3440_1_1522 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2763 I A C) (ec1702_3440_1_694 I A C) (ec1702_3440_1_1494 I A C) ec1702_3440_1_1120 ec1702_3440_1_806 (ec1702_3440_1_2792 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_1002 (nat_lit 3) (ec1702_3440_1_2754 I A C ec1702_3440_1_217 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2022 I A C) (ec1702_3440_1_2755 I A C))) (ec1702_3440_1_2764 I A C ec1702_3440_1_135 (ec1702_3440_1_1494 I A C) ec1702_3440_1_724 (ec1702_3440_1_3728 I A C)) (ec1702_3440_1_1245 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5199 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1685 (ec1702_3440_1_4358 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1685 ec1702_3440_1_1332 (ec1702_3440_1_4358 I A ec_h0 C n) (ec1702_3440_1_5067 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5200 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1685) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1685 ec1702_3440_1_1332 (ec1702_3440_1_4358 I A ec_h0 C n) (ec1702_3440_1_5067 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5205 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_3456 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2902 ec1702_3440_1_3456) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_2902 ec1702_3440_1_3456 (ec1702_3440_1_5066 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5226 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_60 n) ec1702_3440_1_2607 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2794 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2794 ec1702_3440_1_2607 (ec1702_3440_1_5126 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5245 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_465 (ec1702_3440_1_1574 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) (Nat.add ec1702_3440_1_1655 ec1702_3440_1_1633) ec1702_3440_1_465 (ec1702_3440_1_1574 I A C) (Nat.mul (nat_lit 1275) ec1702_3440_1_554) (Nat.mul (nat_lit 128) ec1702_3440_1_854) (ec1702_3440_1_2790 I A C ec1702_3440_1_306 ec1702_3440_1_554 (nat_lit 1275) (ec1702_3440_1_2764 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) (ec1702_3440_1_3968 I A C))) (ec1702_3440_1_2792 I A C (ec1702_3440_1_1494 I A C) ec1702_3440_1_854 (nat_lit 128) (ec1702_3440_1_2754 I A C ec1702_3440_1_135 (ec1702_3440_1_1494 I A C) ec1702_3440_1_724 (ec1702_3440_1_3728 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5197 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5248 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1516 (ec1702_3440_1_4253 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1516 ec1702_3440_1_167 (ec1702_3440_1_4253 I A ec_h0 C n) (ec1702_3440_1_5125 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5250 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1516) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1516 ec1702_3440_1_167 (ec1702_3440_1_4253 I A ec_h0 C n) (ec1702_3440_1_5125 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5289 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_60 n) ec1702_3440_1_2686 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2879 ec1702_3440_1_2686) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2879 ec1702_3440_1_2686 (ec1702_3440_1_5200 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5300 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add ec1702_3440_1_950 ec1702_3440_1_1275) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3182 I A C ec1702_3440_1_465 (ec1702_3440_1_1574 I A C) ec1702_3440_1_950 ec1702_3440_1_1275 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3179 I A C) ec1702_3440_1_306 ec1702_3440_1_855 (nat_lit 1275) (ec1702_3440_1_3180 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10732)) (ec1702_3440_1_4282 I A C))) (ec1702_3440_1_3191 I A C (ec1702_3440_1_1494 I A C) ec1702_3440_1_1183 (nat_lit 128) (ec1702_3440_1_3169 I A C ec1702_3440_1_359 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2327 (ec1702_3440_1_3173 I A C))) (ec1702_3440_1_5245 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5310 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) ec1702_3440_1_1155 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add ec1702_3440_1_1742 ec1702_3440_1_1155) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3187 I A C ec1702_3440_1_1742 ec1702_3440_1_1155 Bool.false Bool.true (ec1702_3440_1_5300 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5311 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1613 (ec1702_3440_1_4335 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1613 ec1702_3440_1_167 (ec1702_3440_1_4335 I A ec_h0 C n) (ec1702_3440_1_5199 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5344 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1913 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1439) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1439 (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_4186 I A ec_h0 C n) (ec1702_3440_1_5248 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5345 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_1913 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1439) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1439 (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_4186 I A ec_h0 C n) (ec1702_3440_1_5248 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5346 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1439 (ec1702_3440_1_4186 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1439 (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_4186 I A ec_h0 C n) (ec1702_3440_1_5248 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5352 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add ec1702_3440_1_1742 ec1702_3440_1_1155) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5310 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3185 I A C ec1702_3440_1_962 Bool.true (nat_lit 122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3179 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_710 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3179 I A C)) (ec1702_3440_1_4356 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5391 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_1716 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1515) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1515 (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_4288 I A ec_h0 C n) (ec1702_3440_1_5311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5392 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1515 (ec1702_3440_1_4288 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1515 (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_4288 I A ec_h0 C n) (ec1702_3440_1_5311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5393 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1716 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1515) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1515 (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_4288 I A ec_h0 C n) (ec1702_3440_1_5311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5397 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1360 ec1702_3440_1_2236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1913 I A ec_h0 C) ec1702_3440_1_1360) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_1913 I A ec_h0 C) ec1702_3440_1_1360 ec1702_3440_1_2722 ec1702_3440_1_2236 (ec1702_3440_1_5345 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5399 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_440 I ec_h0)) ec1702_3440_1_3206 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_1564 I A C (ec1702_3440_1_440 I ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2729 ec1702_3440_1_3206) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_1564 I A C (ec1702_3440_1_440 I ec_h0)) ec1702_3440_1_2729 ec1702_3440_1_3206 (ec1702_3440_1_5344 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5405 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_2676 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1375) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1375 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4085 I A ec_h0 C n) (ec1702_3440_1_5346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5406 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1375 (ec1702_3440_1_4085 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1375 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4085 I A ec_h0 C n) (ec1702_3440_1_5346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5407 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2676 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1375) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1375 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4085 I A ec_h0 C n) (ec1702_3440_1_5346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5435 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add ec1702_3440_1_2246 ec1702_3440_1_2278) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3187 I A C ec1702_3440_1_2246 ec1702_3440_1_2278 Bool.false Bool.true (ec1702_3440_1_3187 I A C ec1702_3440_1_1229 ec1702_3440_1_1630 Bool.false Bool.false (ec1702_3440_1_3185 I A C ec1702_3440_1_1091 Bool.false (nat_lit 127) (ec1702_3440_1_3182 I A C ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_939 (nat_lit 0) (ec1702_3440_1_3180 I A C ec1702_3440_1_86 ec1702_3440_1_493 ec1702_3440_1_833 (ec1702_3440_1_4145 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3179 I A C)) ec1702_3440_1_870)) (ec1702_3440_1_3185 I A C ec1702_3440_1_1549 Bool.false (nat_lit 1151) (ec1702_3440_1_3182 I A C ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1099 ec1702_3440_1_710 (ec1702_3440_1_3180 I A C ec1702_3440_1_232 ec1702_3440_1_1342 ec1702_3440_1_1421 (ec1702_3440_1_3943 I A C)) (ec1702_3440_1_4356 I A C) ec1702_3440_1_2585))) (ec1702_3440_1_5352 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5457 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1716 I ec_h0))) (Nat.mul (nat_lit 65536) ec1702_3440_1_2797) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4617 I A ec_h0 C n (ec1702_3440_1_1716 I ec_h0) ec1702_3440_1_2797 (nat_lit 65536) (ec1702_3440_1_5393 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5459 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) (Nat.add ec1702_3440_1_2805 ec1702_3440_1_2296) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2805 ec1702_3440_1_2296 (ec1702_3440_1_5391 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5463 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_2676 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1474) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1474 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4202 I A ec_h0 C n) (ec1702_3440_1_5392 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5464 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1474 (ec1702_3440_1_4202 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1474 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4202 I A ec_h0 C n) (ec1702_3440_1_5392 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5466 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1306) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1306 (ec1702_3440_1_60 n) (ec1702_3440_1_4029 I A ec_h0 C) (ec1702_3440_1_5406 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5467 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1306) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1306 (ec1702_3440_1_60 n) (ec1702_3440_1_4029 I A ec_h0 C) (ec1702_3440_1_5406 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5468 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1306 (ec1702_3440_1_4029 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1306 (ec1702_3440_1_60 n) (ec1702_3440_1_4029 I A ec_h0 C) (ec1702_3440_1_5406 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5493 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_1711 (ec1702_3440_1_1494 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) (Nat.add ec1702_3440_1_2246 ec1702_3440_1_2278) ec1702_3440_1_1711 (ec1702_3440_1_1494 I A C) (Nat.add ec1702_3440_1_908 ec1702_3440_1_1179) (ec1702_3440_1_664 ec1702_3440_1_359) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_3179 I A C) ec1702_3440_1_493 ec1702_3440_1_1393 ec1702_3440_1_908 ec1702_3440_1_1179 (ec1702_3440_1_3169 I A C ec1702_3440_1_86 ec1702_3440_1_493 ec1702_3440_1_833 (ec1702_3440_1_4145 I A C)) (ec1702_3440_1_3191 I A C ec1702_3440_1_1342 ec1702_3440_1_1133 (nat_lit 9) (ec1702_3440_1_3169 I A C ec1702_3440_1_232 ec1702_3440_1_1342 ec1702_3440_1_1421 (ec1702_3440_1_3943 I A C)))) (ec1702_3440_1_3180 I A C ec1702_3440_1_359 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2327 (ec1702_3440_1_3173 I A C)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5435 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5512 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) ec1702_3440_1_3292 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1716 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2835 ec1702_3440_1_3292) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4612 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1716 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) ec1702_3440_1_2835 ec1702_3440_1_3292 (ec1702_3440_1_5457 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5515 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2545 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2625 ec1702_3440_1_2545) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2625 ec1702_3440_1_2545 (ec1702_3440_1_5466 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5521 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_502 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1285) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1285 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3990 I A ec_h0 C) (ec1702_3440_1_5468 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5522 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1285 (ec1702_3440_1_3990 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1285 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3990 I A ec_h0 C) (ec1702_3440_1_5468 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5523 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1285) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1285 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3990 I A ec_h0 C) (ec1702_3440_1_5468 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5533 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1398 (ec1702_3440_1_4132 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1398 (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_4132 I A ec_h0 C n) (ec1702_3440_1_5464 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5534 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_1628 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1398) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1398 (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_4132 I A ec_h0 C n) (ec1702_3440_1_5464 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5535 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1628 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1398) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1398 (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_4132 I A ec_h0 C n) (ec1702_3440_1_5464 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5578 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec1702_3440_1_502 I A C))) (Nat.mul (nat_lit 20) ec1702_3440_1_2574) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4594 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2574 (nat_lit 20) (ec1702_3440_1_5521 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5579 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec1702_3440_1_502 I A C)) (Nat.mul (nat_lit 3) ec1702_3440_1_2545) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4588 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2545 (nat_lit 3) (ec1702_3440_1_5523 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5580 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2545 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1401 ec1702_3440_1_2545 ec1702_3440_1_2237 (ec1702_3440_1_5523 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5585 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_1495 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1162) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1162 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3904 I A ec_h0 C) (ec1702_3440_1_5522 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5586 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1162 (ec1702_3440_1_3904 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1162 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3904 I A ec_h0 C) (ec1702_3440_1_5522 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5587 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1162) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1162 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3904 I A ec_h0 C) (ec1702_3440_1_5522 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5594 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_471 ec1702_3440_1_2110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) (Nat.add ec1702_3440_1_2704 ec1702_3440_1_2110) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471 ec1702_3440_1_2704 ec1702_3440_1_2110 (ec1702_3440_1_5534 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5605 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1318) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1318 (ec1702_3440_1_60 n) (ec1702_3440_1_4113 I A ec_h0 C) (ec1702_3440_1_5533 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5606 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1318) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1318 (ec1702_3440_1_60 n) (ec1702_3440_1_4113 I A ec_h0 C) (ec1702_3440_1_5533 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5607 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1318 (ec1702_3440_1_4113 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1318 (ec1702_3440_1_60 n) (ec1702_3440_1_4113 I A ec_h0 C) (ec1702_3440_1_5533 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5628 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2510 → @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2645 ec1702_3440_1_2510) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4590 I A ec_h0 C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2645 ec1702_3440_1_2510 (ec1702_3440_1_5578 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5642 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_1058 (ec1702_3440_1_3586 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_1058 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3586 I A ec_h0 C) (ec1702_3440_1_5586 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5643 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_3063 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1058) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1058 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3586 I A ec_h0 C) (ec1702_3440_1_5586 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5645 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3063 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1058) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1058 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3586 I A ec_h0 C) (ec1702_3440_1_5586 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5652 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2828 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2490 ec1702_3440_1_2828) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4589 I A ec_h0 C n (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2490 ec1702_3440_1_2828 (ec1702_3440_1_5587 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5657 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2614 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2690 ec1702_3440_1_2614) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2690 ec1702_3440_1_2614 (ec1702_3440_1_5606 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5662 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1270 (ec1702_3440_1_4083 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1270 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4083 I A ec_h0 C) (ec1702_3440_1_5607 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5663 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1270) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1270 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4083 I A ec_h0 C) (ec1702_3440_1_5607 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5685 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1320 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_919) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_919 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3358 I A ec_h0 C) (ec1702_3440_1_5642 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5686 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_1320 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_919) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_919 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3358 I A ec_h0 C) (ec1702_3440_1_5642 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5687 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_919 (ec1702_3440_1_3358 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_919 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3358 I A ec_h0 C) (ec1702_3440_1_5642 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5692 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_3023 I A ec_h0 C) ec1702_3440_1_3350 → @Eq.{1} Real (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2409 ec1702_3440_1_3350) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4595 I A ec_h0 C n (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) ec1702_3440_1_2409 ec1702_3440_1_3350 (ec1702_3440_1_5645 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5709 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1167 (ec1702_3440_1_3938 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1167 (ec1702_3440_1_2673 I A ec_h0 C) (ec1702_3440_1_3938 I A ec_h0 C) (ec1702_3440_1_5662 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5711 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2673 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1167) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1167 (ec1702_3440_1_2673 I A ec_h0 C) (ec1702_3440_1_3938 I A ec_h0 C) (ec1702_3440_1_5662 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5729 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_1494 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_823) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_823 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2954 I ec_h0) (ec1702_3440_1_5687 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5730 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1494 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_823) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_823 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2954 I ec_h0) (ec1702_3440_1_5687 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5731 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_823 (ec1702_3440_1_2954 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_823 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2954 I ec_h0) (ec1702_3440_1_5687 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5733 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_2676 I A ec_h0 C) ec1702_3440_1_2678 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C)) (Nat.add ec1702_3440_1_2359 ec1702_3440_1_2678) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C) ec1702_3440_1_2359 ec1702_3440_1_2678 (ec1702_3440_1_5686 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5734 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_1743 I A C) ec1702_3440_1_3282 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2367 ec1702_3440_1_3282) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) ec1702_3440_1_2367 ec1702_3440_1_3282 (ec1702_3440_1_5685 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5752 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1110) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1110 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3862 I A ec_h0 C) (ec1702_3440_1_5709 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5754 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_1110 (ec1702_3440_1_3862 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_1110 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3862 I A ec_h0 C) (ec1702_3440_1_5709 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5756 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) ec1702_3440_1_3380 → @Eq.{1} Real (ec1702_3440_1_2673 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2549 ec1702_3440_1_3380) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4614 I A ec_h0 C n (ec1702_3440_1_2673 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) ec1702_3440_1_2549 ec1702_3440_1_3380 (ec1702_3440_1_5711 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5765 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (ec1702_3440_1_440 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_604) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_604 (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2631 (ec1702_3440_1_5731 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5766 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_440 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_604) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_604 (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2631 (ec1702_3440_1_5731 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5767 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_604 ec1702_3440_1_2631 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_604 (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2631 (ec1702_3440_1_5731 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5768 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_440 I ec_h0)) (Nat.add ec1702_3440_1_2315 ec1702_3440_1_2235) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2315 ec1702_3440_1_2235 (ec1702_3440_1_5729 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5769 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_694 I A C) ec1702_3440_1_2606 → @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2289 ec1702_3440_1_2606) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4595 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_2289 ec1702_3440_1_2606 (ec1702_3440_1_5730 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5792 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3063 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_943) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_943 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3478 I A C) (ec1702_3440_1_5754 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5794 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_943 (ec1702_3440_1_3478 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_943 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3478 I A C) (ec1702_3440_1_5754 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5795 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_3063 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2921 ec1702_3440_1_2390) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4595 I A ec_h0 C n (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_3063 I A ec_h0 C) ec1702_3440_1_2921 ec1702_3440_1_2390 (ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1852 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4569 I A ec_h0 C n) (ec1702_3440_1_4586 I A ec_h0 C n)) (ec1702_3440_1_5643 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5798 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_397) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_397 ec1702_3440_1_1342 ec1702_3440_1_1666 (ec1702_3440_1_5767 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5799 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_397) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_397 ec1702_3440_1_1342 ec1702_3440_1_1666 (ec1702_3440_1_5767 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5800 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_397 ec1702_3440_1_1666 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_397 ec1702_3440_1_1342 ec1702_3440_1_1666 (ec1702_3440_1_5767 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5801 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (ec1702_3440_1_60 n) ec1702_3440_1_2607 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2263 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) ec1702_3440_1_2263 ec1702_3440_1_2607 (ec1702_3440_1_5766 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5802 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2900 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2503 ec1702_3440_1_2900) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4612 I A ec_h0 C n (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2503 ec1702_3440_1_2900 (ec1702_3440_1_5752 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5816 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2921 ec1702_3440_1_2390) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5795 I A ec_h0 C n (ec1702_3440_1_4531 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5829 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_202) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_202 ec1702_3440_1_182 ec1702_3440_1_1291 (ec1702_3440_1_5800 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5830 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_202 ec1702_3440_1_1291 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_202 ec1702_3440_1_182 ec1702_3440_1_1291 (ec1702_3440_1_5800 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5832 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec1702_3440_1_1342) (Nat.mul (nat_lit 2) ec1702_3440_1_2138) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4602 I A ec_h0 C n (nat_lit 2) (ec1702_3440_1_5798 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5833 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_2156) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4594 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2156 (nat_lit 594) (ec1702_3440_1_5799 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5834 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342) (Nat.mul (nat_lit 1) ec1702_3440_1_2138) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4602 I A ec_h0 C n (nat_lit 1) (ec1702_3440_1_5798 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5836 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_703 (ec1702_3440_1_3177 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_703 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3177 I A C) (ec1702_3440_1_5794 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5837 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_1320 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_703) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_703 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3177 I A C) (ec1702_3440_1_5794 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5842 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_3023 I A ec_h0 C) ec1702_3440_1_3382 → @Eq.{1} Real (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2398 ec1702_3440_1_3382) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4614 I A ec_h0 C n (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) ec1702_3440_1_2398 ec1702_3440_1_3382 (ec1702_3440_1_5792 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5862 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3490) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3490 Bool.false (nat_lit 255) (ec1702_3440_1_5816 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5870 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) ec1702_3440_1_41 ec1702_3440_1_681 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4583 I A ec_h0 C n ec1702_3440_1_41 ec1702_3440_1_165 ec1702_3440_1_681 (ec1702_3440_1_5830 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5873 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182) (Nat.mul (nat_lit 256) ec1702_3440_1_2094) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4588 I A ec_h0 C n ec1702_3440_1_182 ec1702_3440_1_2094 (nat_lit 256) (ec1702_3440_1_5829 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5875 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_291 ec1702_3440_1_2149 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2267 ec1702_3440_1_2149) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4591 I A ec_h0 C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_2267 ec1702_3440_1_2149 (ec1702_3440_1_5833 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5878 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_593 ec1702_3440_1_2615 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_593 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2615 (ec1702_3440_1_5836 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5879 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_1494 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_593) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_593 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2615 (ec1702_3440_1_5836 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5880 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_2676 I A ec_h0 C) ec1702_3440_1_2742 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C)) (Nat.add ec1702_3440_1_2343 ec1702_3440_1_2742) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C) ec1702_3440_1_2343 ec1702_3440_1_2742 (ec1702_3440_1_5837 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5896 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2794 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5226 I A ec_h0 C n (ec1702_3440_1_5467 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5904 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 205424)) (ec1702_3440_1_5870 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5905 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 205424)) (ec1702_3440_1_5870 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5909 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_389 ec1702_3440_1_1687 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_389 ec1702_3440_1_1342 ec1702_3440_1_1687 (ec1702_3440_1_5878 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5910 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_389) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_389 ec1702_3440_1_1342 ec1702_3440_1_1687 (ec1702_3440_1_5878 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5911 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_389) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_389 ec1702_3440_1_1342 ec1702_3440_1_1687 (ec1702_3440_1_5878 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5917 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2794 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5896 I A ec_h0 C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5932 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2490 ec1702_3440_1_2828) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5652 I A ec_h0 C n (ec1702_3440_1_5010 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5936 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_2138 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_1988 ec1702_3440_1_2138) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4590 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1988 ec1702_3440_1_2138 (ec1702_3440_1_5905 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5949 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_257) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_257 ec1702_3440_1_182 ec1702_3440_1_1289 (ec1702_3440_1_5909 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5950 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_257 ec1702_3440_1_1289 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_257 ec1702_3440_1_182 ec1702_3440_1_1289 (ec1702_3440_1_5909 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5952 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_2265) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4617 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2265 (nat_lit 594) (ec1702_3440_1_5911 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5953 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342) (Nat.mul (nat_lit 1) ec1702_3440_1_2269) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4613 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2269 (nat_lit 1) (ec1702_3440_1_5910 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5960 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3839)) ec1702_3440_1_3476) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3476 Bool.false (nat_lit 3839) (ec1702_3440_1_5917 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5971 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1989) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4589 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4585 I A ec_h0 C n)) (ec1702_3440_1_5904 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5972 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1989) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5971 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5976 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2996 I A ec_h0 C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2931 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4592 I A ec_h0 C n (ec1702_3440_1_2996 I A ec_h0 C) ec1702_3440_1_1401 ec1702_3440_1_2931 ec1702_3440_1_2237 (ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1852 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4569 I A ec_h0 C n) (ec1702_3440_1_4586 I A ec_h0 C n)) (ec1702_3440_1_5834 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5985 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) ec1702_3440_1_138 ec1702_3440_1_851 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4604 I A ec_h0 C n ec1702_3440_1_138 ec1702_3440_1_165 ec1702_3440_1_851 (ec1702_3440_1_5950 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5987 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182) (Nat.mul (nat_lit 256) ec1702_3440_1_2205) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4613 I A ec_h0 C n ec1702_3440_1_182 ec1702_3440_1_2205 (nat_lit 256) (ec1702_3440_1_5949 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5992 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_291 ec1702_3440_1_2243 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2304 ec1702_3440_1_2243) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_2304 ec1702_3440_1_2243 (ec1702_3440_1_5952 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5995 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3495 ec1702_3440_1_3403) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3495 ec1702_3440_1_3403 Bool.false Bool.false (ec1702_3440_1_5960 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6001 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 11213)) ec1702_3440_1_2064) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_2064 Bool.true (nat_lit 11213) (ec1702_3440_1_5972 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6005 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2879 ec1702_3440_1_2686) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5289 I A ec_h0 C n (ec1702_3440_1_5605 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6011 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55902212)) (ec1702_3440_1_5985 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6024 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2879 ec1702_3440_1_2686) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6005 I A ec_h0 C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6025 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2911 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4801 I A ec_h0 C n (ec1702_3440_1_5834 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6029 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec1702_3440_1_306) (Nat.mul (nat_lit 1048576) ec1702_3440_1_2066) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4624 I A ec_h0 C n (nat_lit 1048576) (ec1702_3440_1_6011 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6030 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec1702_3440_1_306) (Nat.mul (nat_lit 2) ec1702_3440_1_2066) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4624 I A ec_h0 C n (nat_lit 2) (ec1702_3440_1_6011 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6044 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1048575)) ec1702_3440_1_3510) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3510 Bool.false (nat_lit 1048575) (ec1702_3440_1_6024 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6054 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2996 I A ec_h0 C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2964 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_2996 I A ec_h0 C) ec1702_3440_1_1401 ec1702_3440_1_2964 ec1702_3440_1_2307 (ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1955 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4578 I A ec_h0 C n) (ec1702_3440_1_4605 I A ec_h0 C n)) (ec1702_3440_1_5953 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6055 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2503 ec1702_3440_1_2900) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5802 I A ec_h0 C n (ec1702_3440_1_5065 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6057 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2859 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4986 I A ec_h0 C n (ec1702_3440_1_5834 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6060 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2625 ec1702_3440_1_2545) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5515 I A ec_h0 C n (ec1702_3440_1_5523 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6078 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2625 ec1702_3440_1_2545) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6060 I A ec_h0 C n (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6088 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1628 I ec_h0)) (ec1702_3440_1_2036 ec1702_3440_1_1398) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 55902212) ec1702_3440_1_1992 (Nat.add (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_2036 ec1702_3440_1_1398) (Nat.mul (nat_lit 2) ec1702_3440_1_2066))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) s → @LE.le.{0} Real Real.instLE ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) (Nat.mul (nat_lit 2) ec1702_3440_1_2066) (ec1702_3440_1_2036 ec1702_3440_1_1398) (ec1702_3440_1_6030 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6089 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 4095)) ec1702_3440_1_3379) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3379 Bool.false (nat_lit 4095) (ec1702_3440_1_6078 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6090 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2945 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4852 I A ec_h0 C n (ec1702_3440_1_5953 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6094 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2908 ec1702_3440_1_3438) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4811 I A ec_h0 C n (ec1702_3440_1_5976 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6095 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C)) (Nat.add ec1702_3440_1_2359 ec1702_3440_1_2678) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5733 I A ec_h0 C n (ec1702_3440_1_5405 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6107 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2645 ec1702_3440_1_2510) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5628 I A ec_h0 C n (ec1702_3440_1_5585 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6108 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2645 ec1702_3440_1_2510) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6107 I A ec_h0 C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6115 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2923 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5039 I A ec_h0 C n (ec1702_3440_1_5953 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6132 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3366) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3366 Bool.false (nat_lit 255) (ec1702_3440_1_6108 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6140 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1913 I A ec_h0 C) ec1702_3440_1_1360) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5397 I A ec_h0 C n (ec1702_3440_1_5832 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6146 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2690 ec1702_3440_1_2614) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5657 I A ec_h0 C n (ec1702_3440_1_5663 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6147 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2263 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5801 I A ec_h0 C n (ec1702_3440_1_5467 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6152 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2862 ec1702_3440_1_3409) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5002 I A ec_h0 C n (ec1702_3440_1_6025 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6153 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2690 ec1702_3440_1_2614) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6146 I A ec_h0 C n (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6156 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_3263 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2943 ec1702_3440_1_3489) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4863 I A ec_h0 C n (ec1702_3440_1_6054 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6159 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2289 ec1702_3440_1_2606) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5769 I A ec_h0 C n (ec1702_3440_1_5579 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6160 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2289 ec1702_3440_1_2606) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6159 I A ec_h0 C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6164 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1048575)) ec1702_3440_1_3412) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3412 Bool.false (nat_lit 1048575) (ec1702_3440_1_6153 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6167 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) (Nat.add ec1702_3440_1_2805 ec1702_3440_1_2296) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5459 I A ec_h0 C n (ec1702_3440_1_5879 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6171 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C)) (Nat.add ec1702_3440_1_2343 ec1702_3440_1_2742) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5880 I A ec_h0 C n (ec1702_3440_1_5463 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6174 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3321) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3321 Bool.false (nat_lit 255) (ec1702_3440_1_6160 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6175 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2676 I A ec_h0 C)) (ec1702_3440_1_1966 ec1702_3440_1_1375) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205424) ec1702_3440_1_1945 (Nat.add (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1966 ec1702_3440_1_1375) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_2676 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_2676 I A ec_h0 C) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236) (ec1702_3440_1_1966 ec1702_3440_1_1375) (ec1702_3440_1_6140 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6178 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2263 ec1702_3440_1_2607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6147 I A ec_h0 C n (ec1702_3440_1_4702 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6181 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3443 ec1702_3440_1_3506) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3443 ec1702_3440_1_3506 Bool.false Bool.true (ec1702_3440_1_6164 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6184 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2545 ec1702_3440_1_2237) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5580 I A ec_h0 C n (ec1702_3440_1_5834 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6186 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3344 ec1702_3440_1_3504) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3344 ec1702_3440_1_3504 Bool.false Bool.false (ec1702_3440_1_6174 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6191 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3291) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3291 Bool.false (nat_lit 255) (ec1702_3440_1_6178 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6195 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2845 ec1702_3440_1_3397) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5147 I A ec_h0 C n (ec1702_3440_1_6057 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6203 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2927 ec1702_3440_1_3474) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5051 I A ec_h0 C n (ec1702_3440_1_6090 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6207 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3327 ec1702_3440_1_4125) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3327 ec1702_3440_1_4125 Bool.false Bool.false (ec1702_3440_1_6191 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6211 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_440 I ec_h0)) (Nat.add ec1702_3440_1_2315 ec1702_3440_1_2235) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5768 I A ec_h0 C n (ec1702_3440_1_5765 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6229 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2902 ec1702_3440_1_3456) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5205 I A ec_h0 C n (ec1702_3440_1_6115 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6245 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) (Nat.add ec1702_3440_1_2704 ec1702_3440_1_2110) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5594 I A ec_h0 C n (ec1702_3440_1_6029 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6263 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_1988 ec1702_3440_1_2138) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5936 I A ec_h0 C n (ec1702_3440_1_5798 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6264 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 55902212) ec1702_3440_1_1992 (Nat.add (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_2036 ec1702_3440_1_1398) (Nat.mul (nat_lit 2) ec1702_3440_1_2066))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) s → @LE.le.{0} Real Real.instLE ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6088 I A ec_h0 C n (ec1702_3440_1_5535 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6265 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 55902212) ec1702_3440_1_1992 (Nat.add (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (ec1702_3440_1_2036 ec1702_3440_1_1398) (Nat.mul (nat_lit 2) ec1702_3440_1_2066))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) s → @LE.le.{0} Real Real.instLE ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6264 I A ec_h0 C n (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6266 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) s → @LE.le.{0} Real Real.instLE ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6265 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6267 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) Bool.true → @LE.le.{0} Real Real.instLE ec1702_3440_1_483 (ec1702_3440_1_1628 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6266 I A ec_h0 C n Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6268 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_1988 ec1702_3440_1_2138) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6263 I A ec_h0 C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6270 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2267 ec1702_3440_1_2149) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5875 I A ec_h0 C n (ec1702_3440_1_5873 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6271 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2267 ec1702_3440_1_2149) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6270 I A ec_h0 C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6277 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 11213)) ec1702_3440_1_3060) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3060 Bool.false (nat_lit 11213) (ec1702_3440_1_6268 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6278 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 14)) ec1702_3440_1_3159) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3159 Bool.false (nat_lit 14) (ec1702_3440_1_6271 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6284 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3102 ec1702_3440_1_3388) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3102 ec1702_3440_1_3388 Bool.false Bool.false (ec1702_3440_1_6277 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6285 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_2130 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3201 ec1702_3440_1_2130) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3201 ec1702_3440_1_2130 Bool.false Bool.true (ec1702_3440_1_6278 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6289 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205424) ec1702_3440_1_1945 (Nat.add (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1966 ec1702_3440_1_1375) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_2676 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6175 I A ec_h0 C n (ec1702_3440_1_5407 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6290 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205424) ec1702_3440_1_1945 (Nat.add (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (ec1702_3440_1_1966 ec1702_3440_1_1375) (Nat.add ec1702_3440_1_2722 ec1702_3440_1_2236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_2676 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6289 I A ec_h0 C n (nat_lit 255)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6291 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_2676 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6290 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6293 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2409 ec1702_3440_1_3350) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5692 I A ec_h0 C n (ec1702_3440_1_6095 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6309 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2304 ec1702_3440_1_2243) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5992 I A ec_h0 C n (ec1702_3440_1_5987 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6310 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2304 ec1702_3440_1_2243) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6309 I A ec_h0 C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6315 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_1564 I A C (ec1702_3440_1_440 I ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2729 ec1702_3440_1_3206) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5399 I A ec_h0 C n (ec1702_3440_1_6211 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6322 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 4095)) ec1702_3440_1_3208) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3208 Bool.false (nat_lit 4095) (ec1702_3440_1_6310 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6327 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3244 ec1702_3440_1_3533) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3244 ec1702_3440_1_3533 Bool.false Bool.false (ec1702_3440_1_6322 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6334 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2673 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_1494 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2549 ec1702_3440_1_3380) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5756 I A ec_h0 C n (ec1702_3440_1_6167 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6337 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2367 ec1702_3440_1_3282) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5734 I A ec_h0 C n (ec1702_3440_1_6184 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6342 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3495 ec1702_3440_1_3403) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5995 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6089 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6351 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1716 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_471) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2835 ec1702_3440_1_3292) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5512 I A ec_h0 C n (ec1702_3440_1_6245 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6352 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2835 ec1702_3440_1_3292) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6351 I A ec_h0 C n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_1628 I ec_h0)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec1702_3440_1_1525 I ec_h0)).1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6353 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3023 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2398 ec1702_3440_1_3382) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5842 I A ec_h0 C n (ec1702_3440_1_6171 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6354 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4250 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3895 ec1702_3440_1_4250) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3895 ec1702_3440_1_4250 Bool.false Bool.true (ec1702_3440_1_6342 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6363 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3917 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3705 ec1702_3440_1_3917) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3705 ec1702_3440_1_3917 Bool.true Bool.true (ec1702_3440_1_6352 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6367 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3344 ec1702_3440_1_3504) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6186 I A ec_h0 C n (ec1702_3440_1_5862 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6375 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4118 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3890 ec1702_3440_1_4118) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3890 ec1702_3440_1_4118 Bool.false Bool.false (ec1702_3440_1_6367 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6420 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3201 ec1702_3440_1_2130) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6285 I A ec_h0 C n (ec1702_3440_1_6001 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6424 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3801 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3567 ec1702_3440_1_3801) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3567 ec1702_3440_1_3801 Bool.true Bool.false (ec1702_3440_1_6420 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6435 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3102 ec1702_3440_1_3388) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6284 I A ec_h0 C n (ec1702_3440_1_6132 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6443 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3244 ec1702_3440_1_3533) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6327 I A ec_h0 C n (ec1702_3440_1_6044 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6450 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4184 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3877 ec1702_3440_1_4184) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3877 ec1702_3440_1_4184 Bool.false Bool.true (ec1702_3440_1_6443 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6507 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3567 ec1702_3440_1_3801) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6424 I A ec_h0 C n (ec1702_3440_1_6435 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6508 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_4088 ec1702_3440_1_4355) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_4088 ec1702_3440_1_4355 Bool.true Bool.false (ec1702_3440_1_6507 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6562 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), Not (ec1702_3440_1_18 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_1767 I A C n)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1767 I A C n) (ec1702_3440_1_6560 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (h : Not (ec1702_3440_1_18 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_1767 I A C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec1702_3440_1_6560 I A C n) (ec1702_3440_1_1767 I A C n) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6581 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_1429 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1436 I A C

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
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
@[reducible] noncomputable def ec27162_7006_1_580 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_7006_1_466

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


