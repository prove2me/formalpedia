-- Prove2me | Definitions.hex_32.hex_5f.Def_OAIQ844VE112
-- name    : OAIQ844VE112
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:46.748072+00:00
-- url     : https://prove2.me/theorems/325f91bc-c51d-58bc-889b-b1ebc5cf8b69
-- title:
--   Definitions bundle OAIQ844VE112 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 406 declarations of OpenAI's Lean: 399 definitions and 7 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1037`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1297`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1350`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1358`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1383`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1399`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1401`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1405` and 359 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE083`, `OAIQ844VE084`, `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE087`, `OAIQ844VE088` and `OAIQ844VE089` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE129`, `OAIQ844VE130`, `OAIQ844VE131`, `OAIQ844VE132` and `OAIQ844VE133`.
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_21.hex_3f.Def_OAIQ844VE083
import Definitions.hex_39.hex_81.Def_OAIQ844VE084
import Definitions.hex_52.hex_cb.Def_OAIQ844VE085
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_be.hex_e7.Def_OAIQ844VE087
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_1c.hex_24.Def_OAIQ844VE089

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec76064_2162_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) ec76064_2162_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) ec76064_2162_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) ec76064_2162_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_2162_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) ec76064_2162_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) ec76064_2162_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) ec76064_2162_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_172

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_165

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_195

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_205

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_186

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_170

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_411

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_414

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_489

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_473

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_464

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_533

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_504

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_531

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_567

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_570

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_575

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_563

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_561

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_603

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_633

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_638

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_626

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_683 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_667

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_653

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_657

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_700

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_707

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_706

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_720

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_723

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_748

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_745

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_752

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_782 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_46) :=
  fun (M : Real) ↦ ec76064_2162_1_101 ec76064_2162_1_150 (ec76064_2162_1_627 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_765

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_786 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_775

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_770

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_777

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec76064_2162_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec76064_2162_1_8 ec76064_2162_1_634 ec76064_2162_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_2162_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76064_2162_1_74 ec76064_2162_1_585 ec76064_2162_1_380

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_788

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_786

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_784

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_828 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_2162_1_38) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec76064_2162_1_38 (ec76064_2162_1_613 K) ec76064_2162_1_355

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_829 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) ec76064_2162_1_52) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) ec76064_2162_1_52 (ec76064_2162_1_612 K) ec76064_2162_1_364

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_831 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_13) :=
  ec76064_2162_1_100 ec76064_2162_1_640 ec76064_2162_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_833 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_25 ec76064_2162_1_640 ec76064_2162_1_403

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_824

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_820

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_822

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_62 ec76064_2162_1_634 ec76064_2162_1_382

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_847 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_75 ec76064_2162_1_634 ec76064_2162_1_379

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_850 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_114) :=
  fun (M : Real) ↦ ec76064_2162_1_188 (ec76064_2162_1_490 M) (ec76064_2162_1_550 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_852 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) ec76064_2162_1_113) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) ec76064_2162_1_113 R (ec76064_2162_1_763 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_853 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  fun (M : Real) ↦ ec76064_2162_1_191 (ec76064_2162_1_490 M) (ec76064_2162_1_569 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_854 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  fun (R : Real) ↦ ec76064_2162_1_191 R (ec76064_2162_1_762 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_301 ec76064_2162_1_743

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_859 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_114) :=
  fun (R : Real) ↦ ec76064_2162_1_188 R (ec76064_2162_1_756 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_860 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_837

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_866 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_18) :=
  fun (K : Real) ↦ ec76064_2162_1_116 (ec76064_2162_1_660 K) ec76064_2162_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_835

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_870 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_838

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_301 ec76064_2162_1_766

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_903 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_868

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_906 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_903

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_207) :=
  ec76064_2162_1_282 ec76064_2162_1_95 ec76064_2162_1_774

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_929 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_207) :=
  ec76064_2162_1_282 ec76064_2162_1_91 ec76064_2162_1_769

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_940 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_922

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_947 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_2162_1_107) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec76064_2162_1_107 (ec76064_2162_1_15 K) (ec76064_2162_1_828 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_949 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) ec76064_2162_1_133) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) ec76064_2162_1_133 (ec76064_2162_1_15 K) (ec76064_2162_1_829 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_956 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_119) :=
  fun (K : Real) ↦ ec76064_2162_1_168 ec76064_2162_1_640 (ec76064_2162_1_595 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_961 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec76064_2162_1_301 (ec76064_2162_1_854 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_967 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_973 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) ↦ ec76064_2162_1_276 (ec76064_2162_1_850 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_975 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) ↦ ec76064_2162_1_301 (ec76064_2162_1_853 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_982 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ ec76064_2162_1_276 (ec76064_2162_1_859 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_993 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_114) :=
  fun (M : Real) ↦ ec76064_2162_1_188 ec76064_2162_1_251 (ec76064_2162_1_782 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_940

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_999 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_140) :=
  ec76064_2162_1_732 ec76064_2162_1_616

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1004 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_119) :=
  ec76064_2162_1_168 ec76064_2162_1_95 ec76064_2162_1_831

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1005 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_140) :=
  ec76064_2162_1_732 ec76064_2162_1_618

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1021 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_77) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_77 (ec76064_2162_1_827 K) (ec76064_2162_1_242 b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1037 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  ec76064_2162_1_137 ec76064_2162_1_819 ec76064_2162_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1047 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_122) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_122 ec76064_2162_1_634 ec76064_2162_1_682

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1050 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) ec76064_2162_1_139) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) ec76064_2162_1_139 (ec76064_2162_1_540 R) (ec76064_2162_1_758 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1054 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76064_2162_1_7) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec76064_2162_1_7 (ec76064_2162_1_612 K) (ec76064_2162_1_730 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1075 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1088 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1095 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_415 ec76064_2162_1_929

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1096 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_415 ec76064_2162_1_928

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1099 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ ec76064_2162_1_274 (ec76064_2162_1_956 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_306 ec76064_2162_1_1005

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_274 ec76064_2162_1_1004

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_306 ec76064_2162_1_999

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1153 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_73 (ec76064_2162_1_1053 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_2162_1_201 ec76064_2162_1_1037

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1179 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1182 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_108) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_108 (ec76064_2162_1_540 R) ec76064_2162_1_847

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1201 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_104 ec76064_2162_1_634 ec76064_2162_1_833

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1231 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_127) :=
  fun (K : Real) ↦ ec76064_2162_1_174 (ec76064_2162_1_613 K) (ec76064_2162_1_866 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1264 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_172) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_172 (ec76064_2162_1_78 R) (ec76064_2162_1_1182 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1284 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1293 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K b : Real) ↦ ec76064_2162_1_73 (ec76064_2162_1_1256 K b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1294 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_73 (ec76064_2162_1_1255 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1297 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_212) :=
  fun (M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76064_2162_1_212 ec76064_2162_1_634 (ec76064_2162_1_993 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1302 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_170) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_170 (ec76064_2162_1_540 R) ec76064_2162_1_1047

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1345 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_47) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_47 (ec76064_2162_1_1255 K b R) ec76064_2162_1_350

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1350 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1358 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_4) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec76064_2162_1_4 (ec76064_2162_1_1276 K b R) ec76064_2162_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1368 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_316) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_316 (ec76064_2162_1_78 R) (ec76064_2162_1_1302 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1383 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (K b R : Real) ↦ ec76064_2162_1_597 R (ec76064_2162_1_1294 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1399 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_131) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_131 (ec76064_2162_1_1164 K b R) ec76064_2162_1_841

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1401 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_128) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_128 (ec76064_2162_1_964 K b) (ec76064_2162_1_1021 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1405 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_264) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_264 ec76064_2162_1_640 (ec76064_2162_1_1264 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1417 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_134) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_134 (ec76064_2162_1_491 R) (ec76064_2162_1_1345 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_166) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_166 (ec76064_2162_1_830 K) ec76064_2162_1_1219

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1452 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_117) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec76064_2162_1_117 ec76064_2162_1_634 (ec76064_2162_1_1358 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1471 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_381) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_381 ec76064_2162_1_640 (ec76064_2162_1_1368 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1474 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (K b : Real) ↦ ec76064_2162_1_137 (ec76064_2162_1_932 K b) (ec76064_2162_1_1293 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1504 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b : Real) ↦ ec76064_2162_1_201 (ec76064_2162_1_1474 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1509 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_127) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_174 (ec76064_2162_1_1379 K b R M) (ec76064_2162_1_781 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1518 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_175) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_175 (ec76064_2162_1_671 K) (ec76064_2162_1_1401 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1528 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_16) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec76064_2162_1_16 (ec76064_2162_1_1465 K b R M) ec76064_2162_1_377

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1536 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_167) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec76064_2162_1_167 (ec76064_2162_1_540 R) (ec76064_2162_1_1452 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1538 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (K b R : Real) ↦ ec76064_2162_1_137 (ec76064_2162_1_1312 K b R) (ec76064_2162_1_1153 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1546 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_195) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_195 ec76064_2162_1_819 (ec76064_2162_1_1399 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1557 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ ec76064_2162_1_201 (ec76064_2162_1_1538 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1566 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  fun (K b R : Real) ↦ ec76064_2162_1_191 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1383 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1573 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1578 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_389) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_389 ec76064_2162_1_834 (ec76064_2162_1_1405 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1591 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_291) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_291 ec76064_2162_1_834 (ec76064_2162_1_1427 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1607 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ ec76064_2162_1_301 (ec76064_2162_1_1566 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1630 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_447) :=
  fun (R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_447 (ec76064_2162_1_43 M) (ec76064_2162_1_1578 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1634 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_414) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_414 ec76064_2162_1_95 (ec76064_2162_1_1591 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1636 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_186) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_186 (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1417 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1638 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_473) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_473 ec76064_2162_1_834 (ec76064_2162_1_1471 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1646 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_258) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_258 (ec76064_2162_1_830 K) (ec76064_2162_1_1518 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1660 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_489) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_489 ec76064_2162_1_89 (ec76064_2162_1_1634 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1676 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_284) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_284 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1546 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1680 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_502) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_502 ec76064_2162_1_88 (ec76064_2162_1_1660 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1681 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_165) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1509 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1684 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_363) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_363 (ec76064_2162_1_660 K) (ec76064_2162_1_1646 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1688 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_305) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_305 ec76064_2162_1_819 (ec76064_2162_1_1636 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1689 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_409) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_409 R (ec76064_2162_1_1676 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1696 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1715 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_126) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec76064_2162_1_126 (ec76064_2162_1_1379 K b R M) (ec76064_2162_1_1528 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1728 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_448) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_448 (ec76064_2162_1_612 K) (ec76064_2162_1_1684 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1729 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_464) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_464 ec76064_2162_1_640 (ec76064_2162_1_1689 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1736 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_205) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec76064_2162_1_205 (ec76064_2162_1_660 K) (ec76064_2162_1_1715 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1737 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_533) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_533 (ec76064_2162_1_15 K) (ec76064_2162_1_1728 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1741 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_567) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_567 (ec76064_2162_1_964 K b) (ec76064_2162_1_1680 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1742 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1750 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_411) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_411 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1688 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1755 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_467) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec76064_2162_1_467 R (ec76064_2162_1_1750 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1763 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_532) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_532 ec76064_2162_1_834 (ec76064_2162_1_1729 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1764 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_561) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_561 (ec76064_2162_1_613 K) (ec76064_2162_1_1737 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1769 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1777 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_504) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_504 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1630 R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1781 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_531) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_531 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1638 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1783 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_570) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_570 (ec76064_2162_1_43 M) (ec76064_2162_1_1763 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1788 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_563) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_563 ec76064_2162_1_95 (ec76064_2162_1_1777 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1789 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_575) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_575 ec76064_2162_1_95 (ec76064_2162_1_1781 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1795 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_603) :=
  fun (K b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec76064_2162_1_603 (ec76064_2162_1_916 K b) (ec76064_2162_1_1764 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1796 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_583) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_583 (ec76064_2162_1_1322 K b R) (ec76064_2162_1_1741 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1812 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_622) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_622 (ec76064_2162_1_78 R) (ec76064_2162_1_1796 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1827 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_600) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_600 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1788 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1828 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_593) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_593 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1789 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1829 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_592) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_592 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1783 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1832 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_667) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_667 (ec76064_2162_1_1269 K b) (ec76064_2162_1_1812 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1833 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_638) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_638 ec76064_2162_1_89 (ec76064_2162_1_1827 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1836 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_626) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_626 ec76064_2162_1_89 (ec76064_2162_1_1828 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1837 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_633) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_633 ec76064_2162_1_95 (ec76064_2162_1_1829 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1840 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_657) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_657 (ec76064_2162_1_546 M) (ec76064_2162_1_1833 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1841 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_677) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_677 (ec76064_2162_1_546 M) (ec76064_2162_1_1836 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1842 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_697) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_697 (ec76064_2162_1_671 K) (ec76064_2162_1_1832 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1845 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_703) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_703 ec76064_2162_1_91 (ec76064_2162_1_1840 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1846 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_687) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_687 ec76064_2162_1_91 (ec76064_2162_1_1841 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1847 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_723) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_723 (ec76064_2162_1_612 K) (ec76064_2162_1_1842 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1849 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_707) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_707 ec76064_2162_1_88 (ec76064_2162_1_1845 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1850 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_720) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_720 ec76064_2162_1_88 (ec76064_2162_1_1846 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1852 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_752) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_752 ec76064_2162_1_91 (ec76064_2162_1_1847 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1853 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_653) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_653 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1837 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1859 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_777) :=
  fun (K b R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) ec76064_2162_1_777 (ec76064_2162_1_15 K) (ec76064_2162_1_1852 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1860 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_700) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_700 ec76064_2162_1_89 (ec76064_2162_1_1853 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1863 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1876 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_745) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_745 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1849 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1877 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_749) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_749 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1850 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1880 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_706) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_706 (ec76064_2162_1_546 M) (ec76064_2162_1_1860 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1885 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_748) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_748 ec76064_2162_1_91 (ec76064_2162_1_1880 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1887 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_775) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_775 (ec76064_2162_1_827 K) (ec76064_2162_1_1876 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1888 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_770) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_770 (ec76064_2162_1_827 K) (ec76064_2162_1_1877 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1890 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_765) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_765 ec76064_2162_1_88 (ec76064_2162_1_1885 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1895 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_786) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_786 (ec76064_2162_1_660 K) (ec76064_2162_1_1887 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1896 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_788) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_788 (ec76064_2162_1_660 K) (ec76064_2162_1_1888 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1897 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_822) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_822 (ec76064_2162_1_613 K) (ec76064_2162_1_1895 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1898 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_820) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_820 (ec76064_2162_1_613 K) (ec76064_2162_1_1896 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1899 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_784) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_784 (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1890 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1903 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_838) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) ec76064_2162_1_838 (ec76064_2162_1_15 K) (ec76064_2162_1_1897 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1904 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_837) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_837 (ec76064_2162_1_15 K) (ec76064_2162_1_1898 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1907 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1924 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1934 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_824) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_824 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1899 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1936 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_835) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_835 (ec76064_2162_1_827 K) (ec76064_2162_1_1934 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1940 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_868) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_868 (ec76064_2162_1_491 R) (ec76064_2162_1_1936 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1946 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_903) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_903 (ec76064_2162_1_660 K) (ec76064_2162_1_1940 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1949 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_922) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_922 (ec76064_2162_1_613 K) (ec76064_2162_1_1946 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1952 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_940) :=
  fun (K b R M : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) ec76064_2162_1_940 (ec76064_2162_1_15 K) (ec76064_2162_1_1949 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1954 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2640 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b : Real) ↦ ec76064_2162_1_1803 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2642 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_448) :=
  fun (K b : Real) ↦ ec76064_2162_1_1728 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2692 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b : Real) ↦ ec76064_2162_1_1504 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2697 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K b : Real) ↦ ec76064_2162_1_1293 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2705 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1153 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2712 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R : Real) ↦ ec76064_2162_1_1557 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2771 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1742 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2780 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_16) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1528 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2789 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1696 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2823 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2789 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2824 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2771 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2825 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_16) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2780 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_88 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec76064_3062_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_3062_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_3062_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_3062_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_3062_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_3062_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec76064_3062_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18576))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_301

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_334

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_367 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_28) :=
  fun (K : Real) ↦ ec76064_3062_1_88 (ec76064_3062_1_40 K) ec76064_3062_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_3062_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76064_3062_1_0 ec76064_3062_1_123 ec76064_3062_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_3062_1_21 ec76064_3062_1_123 ec76064_3062_1_189

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_368

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_51 ec76064_3062_1_182 ec76064_3062_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_443 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec76064_3062_1_404 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_3062_1_87 ec76064_3062_1_74 ec76064_3062_1_382

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_473 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec76064_3062_1_47 (ec76064_3062_1_444 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_3062_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76064_3062_1_48 ec76064_3062_1_376 ec76064_3062_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_493 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_3062_1_8) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec76064_3062_1_8 (ec76064_3062_1_381 K) ec76064_3062_1_238

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_497 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_46 ec76064_3062_1_393 ec76064_3062_1_259

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_499 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_28) :=
  ec76064_3062_1_88 ec76064_3062_1_389 ec76064_3062_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_515 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_3062_1_35) :=
  fun (m : Nat) ↦ ec76064_3062_1_108 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_473 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_3062_1_144 ec76064_3062_1_81 ec76064_3062_1_469

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_554 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_3062_1_114) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec76064_3062_1_114 (ec76064_3062_1_40 K) (ec76064_3062_1_493 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_567 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_91) :=
  fun (K : Real) ↦ ec76064_3062_1_141 ec76064_3062_1_389 (ec76064_3062_1_367 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_569 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_3062_1_91) :=
  ec76064_3062_1_141 ec76064_3062_1_74 ec76064_3062_1_499

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_572 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_3062_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76064_3062_1_110 ec76064_3062_1_393 ec76064_3062_1_380

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_587 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_111 ec76064_3062_1_389 ec76064_3062_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_592 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76064_3062_1_13) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec76064_3062_1_13 (ec76064_3062_1_381 K) (ec76064_3062_1_443 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_683 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_98) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_98 (ec76064_3062_1_379 K) ec76064_3062_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_713 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_149) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_149 (ec76064_3062_1_40 K) (ec76064_3062_1_683 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_714 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_47 (ec76064_3062_1_704 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_744 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_138) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_138 (ec76064_3062_1_456 m) ec76064_3062_1_587

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_774 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_210) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_210 (ec76064_3062_1_383 K) (ec76064_3062_1_713 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_786 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_47 (ec76064_3062_1_778 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_792 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_3062_1_35) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_108 (ec76064_3062_1_531 m K) (ec76064_3062_1_714 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_793 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_218) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_218 ec76064_3062_1_393 (ec76064_3062_1_744 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_813 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_254) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_254 ec76064_3062_1_74 (ec76064_3062_1_793 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_834 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_301) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_301 ec76064_3062_1_75 (ec76064_3062_1_813 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_838 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_257) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_257 (ec76064_3062_1_542 m K) (ec76064_3062_1_774 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_847 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_302) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_302 (ec76064_3062_1_69 m) (ec76064_3062_1_838 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_855 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_334) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_334 (ec76064_3062_1_379 K) (ec76064_3062_1_834 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_859 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_3062_1_35) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_108 (ec76064_3062_1_735 m K) (ec76064_3062_1_786 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_871 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_346) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_346 (ec76064_3062_1_40 K) (ec76064_3062_1_855 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_874 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_321) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_321 (ec76064_3062_1_404 K) (ec76064_3062_1_847 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_886 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_349) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_349 (ec76064_3062_1_381 K) (ec76064_3062_1_874 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_893 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_368) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_368 (ec76064_3062_1_470 m K) (ec76064_3062_1_886 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_897 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_369) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_369 (ec76064_3062_1_780 m K) (ec76064_3062_1_871 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_899 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_391) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_391 ec76064_3062_1_389 (ec76064_3062_1_893 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_903 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_410) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_410 (ec76064_3062_1_456 m) (ec76064_3062_1_899 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_904 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_394) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_394 (ec76064_3062_1_710 m K) (ec76064_3062_1_897 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_907 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_409) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_409 (ec76064_3062_1_495 K) (ec76064_3062_1_904 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_908 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_420) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_420 (ec76064_3062_1_710 m K) (ec76064_3062_1_903 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_911 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_435) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_435 ec76064_3062_1_74 (ec76064_3062_1_908 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_913 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_423) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_423 (ec76064_3062_1_542 m K) (ec76064_3062_1_907 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_914 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_452) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_452 ec76064_3062_1_81 (ec76064_3062_1_911 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_915 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_430) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_430 ec76064_3062_1_78 (ec76064_3062_1_913 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_916 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_463) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_463 ec76064_3062_1_78 (ec76064_3062_1_914 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_919 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_480) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) ec76064_3062_1_480 ec76064_3062_1_75 (ec76064_3062_1_916 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_920 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_451) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_451 (ec76064_3062_1_404 K) (ec76064_3062_1_915 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_937 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_467) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_467 (ec76064_3062_1_69 m) (ec76064_3062_1_920 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_941 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_475) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_475 (ec76064_3062_1_381 K) (ec76064_3062_1_937 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_943 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_485) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_485 ec76064_3062_1_81 (ec76064_3062_1_941 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_946 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_502) :=
  fun (m : Nat) (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) ec76064_3062_1_502 (ec76064_3062_1_470 m K) (ec76064_3062_1_943 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1310 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_714 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_94 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) (ec76064_4235_1_11 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) (nat_lit 1) ec76064_4235_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11528031004))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 89584))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_157 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) (nat_lit 1)) :=
  fun (L : Nat) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) (nat_lit 1) (ec76064_4235_1_129 L H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_21 ec76064_4235_1_68 ec76064_4235_1_104

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec70422_1646_1_474 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_340 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_340 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1646_1_340 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1646_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 32))).1

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

local notation "M" => (C.m : ℝ)

variable (h : C.Bounds n r) {x : I → ℤ}
include h

lemma short_num (hx : ∀ i, Short (M ^ 2 * r) (x i)) (a : A) (i : I) :
    Short (M ^ 4 * r) (eval x (C.N a i)) :=
  (h.eval_aux (h.num a i) hx).1

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3804 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2395 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3807 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2394 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3808 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_449 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2388 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3809 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_449 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2389 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3836 :
    ∀ (I A : Type) {a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A} {motive : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Prop}, motive a → ∀ {b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) a b → motive b :=
  fun (I A : Type) ↦ @ec70991_6921_1_101 I A

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_164 :
    Nat :=
  Nat.mul (nat_lit 262143) ec99356_1262_1_96

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end


