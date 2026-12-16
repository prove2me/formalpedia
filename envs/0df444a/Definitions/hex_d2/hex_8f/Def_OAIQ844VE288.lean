-- Prove2me | Definitions.hex_d2.hex_8f.Def_OAIQ844VE288
-- name    : OAIQ844VE288
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:44:31.45082+00:00
-- url     : https://prove2.me/theorems/d28f546b-7cd3-5783-99fb-5fae01ddf742
-- title:
--   Definitions bundle OAIQ844VE288 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 859 declarations of OpenAI's Lean: 582 definitions and 277 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1048`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1057`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1059`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1064`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1065`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1066`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1067`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1070`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1071`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1092`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1095` and 542 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE275` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE300`.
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
import Definitions.hex_f6.hex_28.Def_OAIQ844VE275

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec97860_2686_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_130

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_118

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_146

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_118

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_130

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_146

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_190 :
    Nat :=
  ec97860_2686_1_173 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_195 :
    Nat :=
  ec97860_2686_1_155 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_197 :
    Nat :=
  ec97860_2686_1_172 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_205 :
    Nat :=
  ec97860_2686_1_175 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_215 :
    Nat :=
  ec97860_2686_1_166 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_232 :
    Nat :=
  ec97860_2686_1_163 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_236 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_196

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_237 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_202

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_238 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_186

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_186

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_203

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_203

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_266 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_271 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_275 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_228

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_199

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_286 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_202

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_228

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_293 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_212

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_196

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_297 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_199

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_301 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_306 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_212

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_210 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_308 :
    Nat :=
  ec97860_2686_1_303 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_309 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_310 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 s ec97860_2686_1_210 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_312 :
    Nat :=
  ec97860_2686_1_166 ec97860_2686_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_315 :
    Nat :=
  ec97860_2686_1_247 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_316 :
    Nat :=
  ec97860_2686_1_269 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_317 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_215

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_318 :
    Nat :=
  ec97860_2686_1_273 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_322 :
    Nat :=
  ec97860_2686_1_243 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_323 :
    Nat :=
  ec97860_2686_1_290 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_327 :
    Nat :=
  ec97860_2686_1_281 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_328 :
    Nat :=
  ec97860_2686_1_294 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_329 :
    Nat :=
  ec97860_2686_1_172 ec97860_2686_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_335 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 s ec97860_2686_1_223 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_338 :
    Nat :=
  ec97860_2686_1_156 ec97860_2686_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_339 :
    Nat :=
  ec97860_2686_1_238 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_340 :
    Nat :=
  ec97860_2686_1_267 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_341 :
    Nat :=
  ec97860_2686_1_275 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_342 :
    Nat :=
  ec97860_2686_1_301 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_343 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_195

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_346 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_347 :
    Nat :=
  ec97860_2686_1_293 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_353 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 s ec97860_2686_1_231 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_359 :
    Nat :=
  ec97860_2686_1_270 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_360 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_365 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_366 :
    Nat :=
  ec97860_2686_1_292 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_367 :
    Nat :=
  ec97860_2686_1_176 ec97860_2686_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_368 :
    Nat :=
  ec97860_2686_1_286 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_371 :
    Nat :=
  ec97860_2686_1_236 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_372 :
    Nat :=
  ec97860_2686_1_297 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_373 :
    Nat :=
  ec97860_2686_1_155 ec97860_2686_1_69

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_374 :
    Nat :=
  ec97860_2686_1_306 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_375 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5776) ec97860_2686_1_210 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_379 :
    Nat :=
  ec97860_2686_1_249 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_381 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec97860_2686_1_231 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_382 :
    Nat :=
  ec97860_2686_1_252 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_383 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_386 :
    Nat :=
  ec97860_2686_1_298 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_218

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_391 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec97860_2686_1_223 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_392 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_393 :
    Nat :=
  ec97860_2686_1_257 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_394 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_398 :
    Nat :=
  ec97860_2686_1_237 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_399 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_205

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_401 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_402 :
    Nat :=
  ec97860_2686_1_255 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_405 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_210 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_406 :
    Nat :=
  ec97860_2686_1_302 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_407 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_354

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_409 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_412 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_413 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_414 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_417 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_422 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_423 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_424 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_425 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_426 :
    Nat :=
  Nat.mul (nat_lit 2125) ec97860_2686_1_322

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_428 :
    Nat :=
  ec97860_2686_1_293 ec97860_2686_1_29

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_429 :
    Nat :=
  ec97860_2686_1_243 ec97860_2686_1_54

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_432 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3236) ec97860_2686_1_364 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_435 :
    Nat :=
  ec97860_2686_1_249 ec97860_2686_1_32

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_436 :
    Nat :=
  ec97860_2686_1_271 ec97860_2686_1_4

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_438 :
    Nat :=
  ec97860_2686_1_292 ec97860_2686_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_440 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_398

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_442 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec97860_2686_1_374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_443 :
    Nat :=
  ec97860_2686_1_273 ec97860_2686_1_28

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_445 :
    Nat :=
  Nat.mul (nat_lit 1127424) ec97860_2686_1_327

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_446 :
    Nat :=
  ec97860_2686_1_409 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_447 :
    Nat :=
  Nat.mul (nat_lit 999998) ec97860_2686_1_374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_449 :
    Nat :=
  Nat.mul (nat_lit 1024287) ec97860_2686_1_402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_450 :
    Nat :=
  ec97860_2686_1_255 ec97860_2686_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_452 :
    Nat :=
  ec97860_2686_1_252 ec97860_2686_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_453 :
    Nat :=
  ec97860_2686_1_269 ec97860_2686_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_455 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_366

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_456 :
    Nat :=
  ec97860_2686_1_238 ec97860_2686_1_54

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_460 :
    Nat :=
  ec97860_2686_1_298 ec97860_2686_1_56

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_461 :
    Nat :=
  ec97860_2686_1_306 ec97860_2686_1_29

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_464 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_465 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 s ec97860_2686_1_364 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_466 :
    Nat :=
  ec97860_2686_1_290 ec97860_2686_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_467 :
    Nat :=
  ec97860_2686_1_286 ec97860_2686_1_12

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_468 :
    Nat :=
  Nat.mul (nat_lit 2) ec97860_2686_1_315

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_470 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_341

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_471 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_323

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_475 :
    Nat :=
  Nat.mul (nat_lit 297) ec97860_2686_1_406

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_476 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_481 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_482 :
    Nat :=
  ec97860_2686_1_411 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_483 :
    Nat :=
  ec97860_2686_1_424 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_486 :
    Nat :=
  ec97860_2686_1_422 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_487 :
    Nat :=
  ec97860_2686_1_423 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_488 :
    Nat :=
  ec97860_2686_1_297 ec97860_2686_1_21

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_491 :
    Nat :=
  ec97860_2686_1_266 ec97860_2686_1_55

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_495 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_329

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_498 :
    Nat :=
  ec97860_2686_1_257 ec97860_2686_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_499 :
    Nat :=
  Nat.mul (nat_lit 2125) ec97860_2686_1_328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_504 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_505 :
    Nat :=
  ec97860_2686_1_247 ec97860_2686_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_507 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec97860_2686_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_508 :
    Nat :=
  ec97860_2686_1_425 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_517 :
    Nat :=
  Nat.mul (nat_lit 2125) ec97860_2686_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_519 :
    Nat :=
  ec97860_2686_1_302 ec97860_2686_1_56

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_522 :
    Nat :=
  ec97860_2686_1_237 ec97860_2686_1_12

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_523 :
    Nat :=
  ec97860_2686_1_413 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_526 :
    Nat :=
  ec97860_2686_1_267 ec97860_2686_1_4

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_527 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_528 :
    Nat :=
  ec97860_2686_1_275 ec97860_2686_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_531 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_367

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_533 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_372

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_534 :
    Nat :=
  Nat.mul (nat_lit 10625) ec97860_2686_1_359

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_537 :
    Nat :=
  ec97860_2686_1_236 ec97860_2686_1_63

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_538 :
    Nat :=
  ec97860_2686_1_301 ec97860_2686_1_32

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_542 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec97860_2686_1_308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_543 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_548 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_316

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_552 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_555 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_471

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_561 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_505

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_562 :
    Nat :=
  ec97860_2686_1_19 ec97860_2686_1_343

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_565 :
    Nat :=
  ec97860_2686_1_249 ec97860_2686_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_570 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_453

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_571 :
    Nat :=
  ec97860_2686_1_306 ec97860_2686_1_141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_574 :
    Nat :=
  Nat.mul (nat_lit 10625) ec97860_2686_1_483

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_575 :
    Nat :=
  ec97860_2686_1_238 ec97860_2686_1_115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_577 :
    Nat :=
  ec97860_2686_1_417 ec97860_2686_1_7

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_579 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_581 :
    Nat :=
  ec97860_2686_1_423 ec97860_2686_1_28

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_584 :
    Nat :=
  Nat.mul (nat_lit 10609) ec97860_2686_1_486

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_588 :
    Nat :=
  ec97860_2686_1_301 ec97860_2686_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_589 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_466

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_591 :
    Nat :=
  Nat.mul (nat_lit 297) ec97860_2686_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_592 :
    Nat :=
  Nat.mul (nat_lit 999999) ec97860_2686_1_446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_594 :
    Nat :=
  ec97860_2686_1_298 ec97860_2686_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_599 :
    Nat :=
  ec97860_2686_1_294 ec97860_2686_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_600 :
    Nat :=
  ec97860_2686_1_275 ec97860_2686_1_151

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_601 :
    Nat :=
  ec97860_2686_1_247 ec97860_2686_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_602 :
    Nat :=
  ec97860_2686_1_290 ec97860_2686_1_136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_605 :
    Nat :=
  ec97860_2686_1_243 ec97860_2686_1_115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_607 :
    Nat :=
  ec97860_2686_1_237 ec97860_2686_1_110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_608 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_526

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_610 :
    Nat :=
  ec97860_2686_1_281 ec97860_2686_1_147

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_612 :
    Nat :=
  ec97860_2686_1_252 ec97860_2686_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_615 :
    Nat :=
  ec97860_2686_1_413 ec97860_2686_1_51

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_617 :
    Nat :=
  ec97860_2686_1_236 ec97860_2686_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_619 :
    Nat :=
  ec97860_2686_1_273 ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_620 :
    Nat :=
  ec97860_2686_1_286 ec97860_2686_1_110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_623 :
    Nat :=
  Nat.mul (nat_lit 64) ec97860_2686_1_456

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_624 :
    Nat :=
  ec97860_2686_1_293 ec97860_2686_1_141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_625 :
    Nat :=
  ec97860_2686_1_269 ec97860_2686_1_136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_628 :
    Nat :=
  ec97860_2686_1_257 ec97860_2686_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_629 :
    Nat :=
  ec97860_2686_1_270 ec97860_2686_1_121

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_630 :
    Nat :=
  ec97860_2686_1_422 ec97860_2686_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_631 :
    Nat :=
  ec97860_2686_1_303 ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_632 :
    Nat :=
  ec97860_2686_1_266 ec97860_2686_1_121

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_635 :
    Nat :=
  ec97860_2686_1_255 ec97860_2686_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_636 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_519

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_638 :
    Nat :=
  Nat.mul (nat_lit 42471420) ec97860_2686_1_436

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_639 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_482

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_640 :
    Nat :=
  ec97860_2686_1_302 ec97860_2686_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_641 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_460

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_643 :
    Nat :=
  ec97860_2686_1_425 ec97860_2686_1_51

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_644 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_528

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_645 :
    Nat :=
  Nat.mul (nat_lit 32768) ec97860_2686_1_498

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_647 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_591

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_650 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8155263)) ec97860_2686_1_543

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_652 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_601

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_653 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1127422)) ec97860_2686_1_533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_654 :
    Nat :=
  ec97860_2686_1_80 ec97860_2686_1_464

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_656 :
    Nat :=
  ec97860_2686_1_413 ec97860_2686_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_663 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_635

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_666 :
    Nat :=
  ec97860_2686_1_409 ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_667 :
    Nat :=
  ec97860_2686_1_423 ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_668 :
    Nat :=
  Nat.mul (nat_lit 20) ec97860_2686_1_565

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_669 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_594

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_671 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_577

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_672 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_602

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_674 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_2686_1_599

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_676 :
    Nat :=
  ec97860_2686_1_425 ec97860_2686_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_678 :
    Nat :=
  Nat.mul (nat_lit 64) ec97860_2686_1_588

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_679 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_620

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_683 :
    Nat :=
  ec97860_2686_1_424 ec97860_2686_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_684 :
    Nat :=
  Nat.mul (nat_lit 16) ec97860_2686_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_685 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_686 :
    Nat :=
  ec97860_2686_1_417 ec97860_2686_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_689 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_2686_1_624

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_690 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_691 :
    Nat :=
  ec97860_2686_1_422 ec97860_2686_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_694 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_625

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_695 :
    Nat :=
  Nat.add ec97860_2686_1_630 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_699 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_640

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_700 :
    Nat :=
  Nat.mul (nat_lit 64) ec97860_2686_1_617

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_701 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_628

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_704 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec97860_2686_1_204 I A C) ec97860_2686_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 10))).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_705 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9584)) ec97860_2686_1_639

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_706 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42471415)) ec97860_2686_1_608

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_711 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_669

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_713 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_656

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_714 :
    Nat :=
  ec97860_2686_1_423 ec97860_2686_1_192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_721 :
    Nat :=
  ec97860_2686_1_417 ec97860_2686_1_218

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_660

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_724 :
    Nat :=
  ec97860_2686_1_411 ec97860_2686_1_209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_730 :
    Nat :=
  ec97860_2686_1_413 ec97860_2686_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_734 :
    Nat :=
  Nat.mul (nat_lit 16) ec97860_2686_1_686

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_735 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_738 :
    Nat :=
  ec97860_2686_1_409 ec97860_2686_1_192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_739 :
    Nat :=
  ec97860_2686_1_425 ec97860_2686_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_740 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_2686_1_204 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_2686_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_204 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_2686_1_204 I A C) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_204 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec97860_2686_1_204 I A C) ec97860_2686_1_145 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_741 :
    Nat :=
  ec97860_2686_1_77 ec97860_2686_1_695

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_746 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_2686_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_204 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec97860_2686_1_740 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_747 :
    Nat :=
  Nat.add ec97860_2686_1_338 ec97860_2686_1_394

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_748 :
    Nat :=
  Nat.add ec97860_2686_1_399 ec97860_2686_1_373

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_736

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_758 :
    Nat :=
  Nat.mul (nat_lit 16) ec97860_2686_1_724

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_761 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_739

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_785 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_755

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_787 :
    Nat :=
  Nat.add ec97860_2686_1_443 ec97860_2686_1_318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_788 :
    Nat :=
  ec97860_2686_1_412 ec97860_2686_1_519

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_750

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_796 :
    Nat :=
  Nat.add ec97860_2686_1_531 ec97860_2686_1_317

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_798 :
    Nat :=
  ec97860_2686_1_414 ec97860_2686_1_452

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_812 :
    Nat :=
  Nat.add ec97860_2686_1_610 ec97860_2686_1_372

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_815 :
    Nat :=
  Nat.add ec97860_2686_1_428 ec97860_2686_1_447

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_817 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_793

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_818 :
    Nat :=
  ec97860_2686_1_412 ec97860_2686_1_640

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_820 :
    Nat :=
  Nat.add ec97860_2686_1_638 ec97860_2686_1_340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_822 :
    Nat :=
  Nat.add ec97860_2686_1_537 ec97860_2686_1_507

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_789

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_824 :
    Nat :=
  ec97860_2686_1_414 ec97860_2686_1_612

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_826 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_785

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_828 :
    Nat :=
  ec97860_2686_1_652 ec97860_2686_1_382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_831 :
    Nat :=
  Nat.add ec97860_2686_1_461 ec97860_2686_1_442

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_834 :
    Nat :=
  Nat.add ec97860_2686_1_455 ec97860_2686_1_438

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_838 :
    Nat :=
  Nat.add ec97860_2686_1_445 ec97860_2686_1_488

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_839 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_840 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_846 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_847 :
    Nat :=
  ec97860_2686_1_80 ec97860_2686_1_788

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_853 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_854 :
    Nat :=
  Nat.add ec97860_2686_1_426 ec97860_2686_1_623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_855 :
    Nat :=
  Nat.add ec97860_2686_1_602 ec97860_2686_1_453

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_856 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_836) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2414064) ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_859 :
    Nat :=
  Nat.add ec97860_2686_1_629 ec97860_2686_1_491

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_863 :
    Nat :=
  ec97860_2686_1_840 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_864 :
    Nat :=
  Nat.add ec97860_2686_1_619 ec97860_2686_1_542

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_868 :
    Nat :=
  Nat.add ec97860_2686_1_429 ec97860_2686_1_575

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_826

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_870 :
    Nat :=
  ec97860_2686_1_846 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_874 :
    Nat :=
  ec97860_2686_1_555 ec97860_2686_1_570

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_877 :
    Nat :=
  ec97860_2686_1_853 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_878 :
    Nat :=
  ec97860_2686_1_552 ec97860_2686_1_643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_880 :
    Nat :=
  ec97860_2686_1_839 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_881 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_836) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2414064) ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_883 :
    Nat :=
  Nat.add ec97860_2686_1_645 ec97860_2686_1_449

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_884 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_836), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 s ec97860_2686_1_836 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2414064) ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_886 :
    Nat :=
  Nat.add ec97860_2686_1_466 ec97860_2686_1_625

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_889 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_836) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2414064) ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_890 :
    Nat :=
  ec97860_2686_1_80 ec97860_2686_1_818

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_891 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (ec97860_2686_1_842 I A C) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_2686_1_842 I A C) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_842 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec97860_2686_1_842 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_893 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_842 I A C) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_842 I A C) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_842 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_898 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_903 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_38

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_905 :
    Nat :=
  Nat.add ec97860_2686_1_517 ec97860_2686_1_678

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_908 :
    Nat :=
  Nat.add ec97860_2686_1_527 ec97860_2686_1_663

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_909 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_38

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_910 :
    Nat :=
  Nat.add ec97860_2686_1_499 ec97860_2686_1_700

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_913 :
    Nat :=
  ec97860_2686_1_555 ec97860_2686_1_694

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_915 :
    Nat :=
  ec97860_2686_1_552 ec97860_2686_1_676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_916 :
    Nat :=
  Nat.add ec97860_2686_1_685 ec97860_2686_1_467

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_920 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_870

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_923 :
    Nat :=
  Nat.add ec97860_2686_1_534 ec97860_2686_1_684

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_924 :
    Nat :=
  Nat.add ec97860_2686_1_440 ec97860_2686_1_679

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_925 :
    Nat :=
  Nat.add ec97860_2686_1_691 ec97860_2686_1_482

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_926 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_928 :
    Nat :=
  Nat.add ec97860_2686_1_668 ec97860_2686_1_538

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_929 :
    Nat :=
  Nat.add ec97860_2686_1_701 ec97860_2686_1_450

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_869

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_937 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_932

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_940 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_878

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_941 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_883

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_945 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_909

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_950 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_886

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_951 :
    Nat :=
  ec97860_2686_1_73 ec97860_2686_1_868

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_955 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_855

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_956 :
    Nat :=
  ec97860_2686_1_77 ec97860_2686_1_859

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_957 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_932

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_958 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_961 :
    Nat :=
  ec97860_2686_1_957 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_962 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_963 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_926

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_965 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_970 :
    Nat :=
  Nat.add ec97860_2686_1_667 ec97860_2686_1_592

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_971 :
    Nat :=
  ec97860_2686_1_937 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_972 :
    Nat :=
  Nat.add ec97860_2686_1_641 ec97860_2686_1_699

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_973 :
    Nat :=
  ec97860_2686_1_711 ec97860_2686_1_636

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_976 :
    Nat :=
  Nat.add ec97860_2686_1_487 ec97860_2686_1_738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_979 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_983 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_903

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_986 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_915

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_987 :
    Nat :=
  ec97860_2686_1_73 ec97860_2686_1_928

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_989 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec97860_2686_1_905

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_991 :
    Nat :=
  ec97860_2686_1_44 ec97860_2686_1_910

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_992 :
    Nat :=
  ec97860_2686_1_19 ec97860_2686_1_924

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_993 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec97860_2686_1_842 I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec97860_2686_1_842 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec97860_2686_1_842 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_149 (nat_lit 2) (ec97860_2686_1_842 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_997 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec97860_2686_1_908

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_998 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec97860_2686_1_925

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1000 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_916

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1001 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4194303)) ec97860_2686_1_929

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1005 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_961

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1008 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1011 :
    Nat :=
  Nat.add ec97860_2686_1_581 ec97860_2686_1_714

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1015 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_979

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1017 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1019 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1020 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1022 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1023 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1026 :
    Nat :=
  Nat.add ec97860_2686_1_690 ec97860_2686_1_656

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1030 :
    Nat :=
  ec97860_2686_1_647 ec97860_2686_1_735

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1031 :
    Nat :=
  Nat.add ec97860_2686_1_574 ec97860_2686_1_734

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1036 :
    Nat :=
  ec97860_2686_1_17 ec97860_2686_1_963

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1044 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_1017

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1048 :
    Nat :=
  ec97860_2686_1_26 ec97860_2686_1_983

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1056 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_1020

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1057 :
    Nat :=
  Nat.mul (nat_lit 2) ec97860_2686_1_1008

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1058 :
    Nat :=
  Nat.add ec97860_2686_1_721 ec97860_2686_1_671

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1059 :
    Nat :=
  Nat.add ec97860_2686_1_584 ec97860_2686_1_758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1062 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1063 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1064 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_1008

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1065 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_143

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1066 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_1017

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1067 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1070 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1071 :
    Nat :=
  ec97860_2686_1_647 ec97860_2686_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1074 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_143

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1075 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_1022

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1080 :
    Nat :=
  ec97860_2686_1_40 ec97860_2686_1_1005

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1081 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_1062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1084 :
    Nat :=
  ec97860_2686_1_652 ec97860_2686_1_798

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1086 :
    Nat :=
  ec97860_2686_1_561 ec97860_2686_1_824

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1088 :
    Nat :=
  Nat.add ec97860_2686_1_713 ec97860_2686_1_730

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1089 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ci I ec_h0 A ec_h2 C n (ec97860_2686_1_914 n c H) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1090 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_1067

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1092 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_434

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1093 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1094 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} A ec_h2)) n :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ca I ec_h0 A ec_h2 C n (ec97860_2686_1_914 n c H) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1095 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_1063

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1096 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n0 I ec_h0 A ec_h2 C n (ec97860_2686_1_914 n c H) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1097 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1099 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.long I ec_h0 A ec_h2 C n (ec97860_2686_1_914 n c H) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1100 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_1074

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1102 :
    Nat :=
  Nat.add ec97860_2686_1_787 ec97860_2686_1_631

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1103 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1110 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_1062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1111 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_434

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1112 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1114 :
    Nat :=
  Nat.mul (nat_lit 2) ec97860_2686_1_1070

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1119 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_1088

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1121 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1064

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1126 :
    Nat :=
  Nat.add ec97860_2686_1_834 ec97860_2686_1_600

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1129 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_569

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1130 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_569

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1138 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_1103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1139 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_609

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1141 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1143 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_1111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1144 :
    Nat :=
  Nat.mul (nat_lit 2) ec97860_2686_1_1093

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1146 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1147 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_609

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1148 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 ec97860_2686_1_228 ec97860_2686_1_981 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1151 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_228 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_228 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1155 :
    Nat :=
  Nat.add ec97860_2686_1_838 ec97860_2686_1_653

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1157 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_478

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1159 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1162 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1163 :
    Nat :=
  Nat.add ec97860_2686_1_674 ec97860_2686_1_822

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1154 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec97860_2686_1_1154

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1168 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1154 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1154 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1154 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1169 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_478

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1171 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1173 :
    Nat :=
  Nat.add ec97860_2686_1_689 ec97860_2686_1_831

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1175 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1184 :
    Nat :=
  Nat.add ec97860_2686_1_820 ec97860_2686_1_706

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1187 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1188 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_737

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1189 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_737

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1195 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_1169

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1198 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_736

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1199 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_736

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1203 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_1171

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1205 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_1175

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1206 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1211 :
    Nat :=
  ec97860_2686_1_73 ec97860_2686_1_1163

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1212 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 ec97860_2686_1_146 ec97860_2686_1_1105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1213 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1215 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1218 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1219 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 ec97860_2686_1_130 ec97860_2686_1_1101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1220 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1223 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_749

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1224 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_749

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1226 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_660

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1227 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_750

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1229 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_750

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1230 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_660

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1241 :
    Nat :=
  ec97860_2686_1_839 ec97860_2686_1_797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1242 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1244 :
    Nat :=
  ec97860_2686_1_853 ec97860_2686_1_789

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1246 :
    Nat :=
  ec97860_2686_1_846 ec97860_2686_1_797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1250 :
    Nat :=
  Nat.mul (nat_lit 20) ec97860_2686_1_1227

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1251 :
    Nat :=
  Nat.add ec97860_2686_1_650 ec97860_2686_1_1001

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1254 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1255 :
    Nat :=
  Nat.mul (nat_lit 20) ec97860_2686_1_1226

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1257 :
    Nat :=
  ec97860_2686_1_840 ec97860_2686_1_789

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1266 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_755

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1267 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1268 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_199 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1269 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1270 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_199 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1271 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_755

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1274 :
    Nat :=
  Nat.mul (nat_lit 20) ec97860_2686_1_1246

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1277 :
    Nat :=
  Nat.add ec97860_2686_1_1011 ec97860_2686_1_666

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1282 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1264 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1264 I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1264 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1286 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1264 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1290 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_785

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1293 :
    Nat :=
  ec97860_2686_1_1119 ec97860_2686_1_643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1294 :
    Nat :=
  Nat.add ec97860_2686_1_683 ec97860_2686_1_1058

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1295 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_785

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1296 :
    Nat :=
  Nat.add ec97860_2686_1_1026 ec97860_2686_1_739

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1297 :
    Nat :=
  Nat.add ec97860_2686_1_741 ec97860_2686_1_998

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1301 :
    Nat :=
  Nat.add ec97860_2686_1_1059 ec97860_2686_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1303 :
    Nat :=
  Nat.add ec97860_2686_1_644 ec97860_2686_1_1126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1305 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_826

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1307 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_826

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1315 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1293

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1318 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1296

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1320 :
    Nat :=
  ec97860_2686_1_77 ec97860_2686_1_1294

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1322 :
    Nat :=
  ec97860_2686_1_937 ec97860_2686_1_869

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1324 :
    Nat :=
  ec97860_2686_1_957 ec97860_2686_1_869

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1326 :
    Nat :=
  Nat.add ec97860_2686_1_874 ec97860_2686_1_950

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1330 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 d) :=
  ec97860_2686_1_476 ec97860_2686_1_1236

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 d t :=
  ec97860_2686_1_481 ec97860_2686_1_1235

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1335 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 ec97860_2686_1_364 ec97860_2686_1_1236 :=
  ec97860_2686_1_465 ec97860_2686_1_1236

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1336 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) ec97860_2686_1_203 (ec97860_2686_1_1260 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1338 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1339 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 ec97860_2686_1_364 ec97860_2686_1_1235 :=
  ec97860_2686_1_465 ec97860_2686_1_1235

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1340 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 d) :=
  ec97860_2686_1_476 ec97860_2686_1_1235

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 d t :=
  ec97860_2686_1_481 ec97860_2686_1_1236

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1344 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1352 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_202 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1358 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_203 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1362 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) ec97860_2686_1_202 (ec97860_2686_1_1259 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1364 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_202 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1366 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364 d) :=
  ec97860_2686_1_504 ec97860_2686_1_1236

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1368 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_203 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1370 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364 d) :=
  ec97860_2686_1_504 ec97860_2686_1_1235

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1372 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) d t :=
  fun (n : Real) ↦ ec97860_2686_1_346 (ec97860_2686_1_1278 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1375 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1377 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1351 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1381 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1351 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1382 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1351 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1383 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1331 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1385 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231 d) :=
  fun (n : Real) ↦ ec97860_2686_1_401 (ec97860_2686_1_1275 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1387 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1357

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1391 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231 d) :=
  fun (n : Real) ↦ ec97860_2686_1_383 (ec97860_2686_1_1275 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1393 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) d t :=
  fun (n : Real) ↦ ec97860_2686_1_346 (ec97860_2686_1_1275 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1394 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1357

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1395 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) ec97860_2686_1_231 (ec97860_2686_1_1278 n) :=
  fun (n : Real) ↦ ec97860_2686_1_353 (ec97860_2686_1_1278 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1397 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231 d) :=
  fun (n : Real) ↦ ec97860_2686_1_383 (ec97860_2686_1_1278 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1398 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) ec97860_2686_1_231 (ec97860_2686_1_1275 n) :=
  fun (n : Real) ↦ ec97860_2686_1_353 (ec97860_2686_1_1275 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1399 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1331 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1331 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1331 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1400 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1357

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1401 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1402 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1357 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1357

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1405 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1351 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1406 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231 d) :=
  fun (n : Real) ↦ ec97860_2686_1_401 (ec97860_2686_1_1278 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1409 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1351 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1351 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1410 :
    Nat :=
  Nat.add ec97860_2686_1_913 ec97860_2686_1_955

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1411 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1357 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1357

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1413 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1331 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1331 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1331 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1414 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1342 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1415 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1418 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1342 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1423 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1384 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231 d) :=
  ec97860_2686_1_401 ec97860_2686_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_210 d) :=
  ec97860_2686_1_405 ec97860_2686_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1429 :
    Nat :=
  ec97860_2686_1_1044 ec97860_2686_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 d t :=
  ec97860_2686_1_309 ec97860_2686_1_1288

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 ec97860_2686_1_231 ec97860_2686_1_1279 :=
  ec97860_2686_1_353 ec97860_2686_1_1279

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 d t :=
  ec97860_2686_1_346 ec97860_2686_1_1279

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_231 d) :=
  ec97860_2686_1_401 ec97860_2686_1_1279

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1436 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_210 d) :=
  ec97860_2686_1_405 ec97860_2686_1_1288

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231 d) :=
  ec97860_2686_1_383 ec97860_2686_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1440 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_231 d) :=
  ec97860_2686_1_383 ec97860_2686_1_1279

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 d t :=
  ec97860_2686_1_309 ec97860_2686_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1444 :
    Nat :=
  Nat.add ec97860_2686_1_920 ec97860_2686_1_965

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1445 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1447 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1384 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1449 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1384 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1384 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 ec97860_2686_1_210 ec97860_2686_1_1288 :=
  ec97860_2686_1_310 ec97860_2686_1_1288

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1451 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_210 d) :=
  ec97860_2686_1_307 ec97860_2686_1_1288

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1452 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 ec97860_2686_1_210 ec97860_2686_1_1289 :=
  ec97860_2686_1_310 ec97860_2686_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 d t :=
  ec97860_2686_1_346 ec97860_2686_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_210 d) :=
  ec97860_2686_1_307 ec97860_2686_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1456 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1373 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1373 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 ec97860_2686_1_231 ec97860_2686_1_1285 :=
  ec97860_2686_1_353 ec97860_2686_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1457 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1457

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1421 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1421

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1464 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1454 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1454

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1457

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1454

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1467 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1421

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1471 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1422

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1473 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1454

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1474 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1422 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1422

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1475 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1457

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1478 :
    Nat :=
  Nat.add ec97860_2686_1_997 ec97860_2686_1_941

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1480 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1481 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_112 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1484 :
    Nat :=
  ec97860_2686_1_945 ec97860_2686_1_1008

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1486 :
    Nat :=
  ec97860_2686_1_1081 ec97860_2686_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1487 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_112 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1489 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_223 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_392 (ec97860_2686_1_1309 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1490 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1495 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_360 (ec97860_2686_1_1309 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1496 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_118 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1498 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_335 (ec97860_2686_1_1309 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1499 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_118 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1501 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1479 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1479 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1479 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1479 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1503 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_365 (ec97860_2686_1_1309 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1504 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1429

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1506 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1509 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) d t :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1510 :
    Nat :=
  Nat.add ec97860_2686_1_898 ec97860_2686_1_1067

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1511 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_186 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1514 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_186 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1518 :
    Nat :=
  ec97860_2686_1_945 ec97860_2686_1_1070

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1519 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1512 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1520 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1486

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1521 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1512 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1522 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1512 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1512 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1523 :
    Nat :=
  ec97860_2686_1_26 ec97860_2686_1_1484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1534 :
    Nat :=
  ec97860_2686_1_17 ec97860_2686_1_1510

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1535 :
    Nat :=
  ec97860_2686_1_26 ec97860_2686_1_1518

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1536 :
    Nat :=
  Nat.add ec97860_2686_1_971 ec97860_2686_1_1093

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1537 :
    Nat :=
  Nat.add ec97860_2686_1_1063 ec97860_2686_1_1023

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1538 :
    Nat :=
  Nat.add ec97860_2686_1_1066 ec97860_2686_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1545 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_198 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1548 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1549 :
    Nat :=
  Nat.add ec97860_2686_1_1110 ec97860_2686_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1553 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1555 :
    Nat :=
  Nat.add ec97860_2686_1_1103 ec97860_2686_1_1019

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1556 :
    Nat :=
  Nat.add ec97860_2686_1_1199 ec97860_2686_1_877

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1557 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_198 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1558 :
    Nat :=
  Nat.add ec97860_2686_1_1075 ec97860_2686_1_1065

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1559 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1552 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1560 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1552 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1552 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1552 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1561 :
    Nat :=
  ec97860_2686_1_40 ec97860_2686_1_1536

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1563 :
    Nat :=
  ec97860_2686_1_74 ec97860_2686_1_1538

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1564 :
    Nat :=
  ec97860_2686_1_57 ec97860_2686_1_1537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1565 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1552 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1552 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1552 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1567 :
    Nat :=
  Nat.add ec97860_2686_1_1048 ec97860_2686_1_1121

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1569 :
    Nat :=
  Nat.add ec97860_2686_1_1056 ec97860_2686_1_1092

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1572 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_212 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1573 :
    Nat :=
  ec97860_2686_1_74 ec97860_2686_1_1549

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1574 :
    Nat :=
  ec97860_2686_1_22 ec97860_2686_1_1555

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1575 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_196 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1576 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_212 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1577 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_196 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1578 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1580 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1556

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1581 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) ec97860_2686_1_212 (ec97860_2686_1_1515 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1582 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1583 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) ec97860_2686_1_196 (ec97860_2686_1_1516 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1585 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1579 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1586 :
    Nat :=
  Nat.add ec97860_2686_1_1097 ec97860_2686_1_1114

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1587 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1579 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1588 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1579 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1589 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1584 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1590 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1584 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1594 :
    Nat :=
  Nat.add ec97860_2686_1_1095 ec97860_2686_1_1143

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1597 :
    Nat :=
  Nat.add ec97860_2686_1_1138 ec97860_2686_1_1100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1599 :
    Nat :=
  ec97860_2686_1_1081 ec97860_2686_1_1159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1600 :
    Nat :=
  ec97860_2686_1_1044 ec97860_2686_1_1189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1603 :
    Nat :=
  Nat.add ec97860_2686_1_1112 ec97860_2686_1_1159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1606 :
    Nat :=
  Nat.add ec97860_2686_1_962 ec97860_2686_1_1244

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1607 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1609 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 94)) ec97860_2686_1_1594

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1610 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_192 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1612 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 98)) ec97860_2686_1_1597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1613 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1599

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1614 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_194 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1615 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1616 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_194 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1618 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1619 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_192 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1621 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1623 :
    Nat :=
  Nat.add ec97860_2686_1_970 ec97860_2686_1_1277

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1624 :
    Nat :=
  Nat.add ec97860_2686_1_1189 ec97860_2686_1_1097

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1626 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1627 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1620 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1628 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1629 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_361 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1630 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1620 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1620 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1620 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1633 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_361 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1634 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1608 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1608 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1608 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1608 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1637 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1622 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1622 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1622 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1638 :
    Nat :=
  ec97860_2686_1_57 ec97860_2686_1_1606

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1639 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1622 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1640 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1603

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1641 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1603

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1642 :
    Nat :=
  Nat.add ec97860_2686_1_1195 ec97860_2686_1_1141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1643 :
    Nat :=
  Nat.add ec97860_2686_1_1205 ec97860_2686_1_1129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1646 :
    Nat :=
  Nat.add ec97860_2686_1_1229 ec97860_2686_1_1090

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1647 :
    Nat :=
  Nat.add ec97860_2686_1_1203 ec97860_2686_1_1139

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1648 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1624

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1656 :
    Nat :=
  Nat.add ec97860_2686_1_1130 ec97860_2686_1_1229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1658 :
    Nat :=
  Nat.add ec97860_2686_1_1146 ec97860_2686_1_1230

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1660 :
    Nat :=
  ec97860_2686_1_59 ec97860_2686_1_1642

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1661 :
    Nat :=
  ec97860_2686_1_43 ec97860_2686_1_1643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1662 :
    Nat :=
  ec97860_2686_1_45 ec97860_2686_1_1647

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1670 :
    Nat :=
  Nat.add ec97860_2686_1_1254 ec97860_2686_1_1144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1672 :
    Nat :=
  Nat.add ec97860_2686_1_1147 ec97860_2686_1_1241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1675 :
    Nat :=
  Nat.add ec97860_2686_1_1031 ec97860_2686_1_1320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1676 :
    Nat :=
  ec97860_2686_1_59 ec97860_2686_1_1658

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1677 :
    Nat :=
  Nat.add ec97860_2686_1_1030 ec97860_2686_1_1318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1680 :
    Nat :=
  ec97860_2686_1_43 ec97860_2686_1_1656

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1682 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ (nat_lit 9)) ec97860_2686_1_924) Bool.false :=
  fun (n : Real) ↦ ec97860_2686_1_1383 n ec97860_2686_1_924 Bool.false (nat_lit 9)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1683 :
    Nat :=
  Nat.add ec97860_2686_1_1257 ec97860_2686_1_1162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1689 :
    Nat :=
  ec97860_2686_1_45 ec97860_2686_1_1672

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1694 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) ec97860_2686_1_160 ec97860_2686_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1579 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec97860_2686_1_160) (Nat.mul n_1 ec97860_2686_1_371) :=
  fun (n : Real) ↦ ec97860_2686_1_1588 n ec97860_2686_1_160 ec97860_2686_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1697 :
    Nat :=
  Nat.add ec97860_2686_1_1071 ec97860_2686_1_1315

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1702 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) ec97860_2686_1_160 ec97860_2686_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec97860_2686_1_160) (Nat.mul n_1 ec97860_2686_1_374) :=
  fun (n : Real) ↦ ec97860_2686_1_1589 n ec97860_2686_1_160 ec97860_2686_1_374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1703 :
    Nat :=
  Nat.add ec97860_2686_1_1250 ec97860_2686_1_1198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1704 :
    Nat :=
  Nat.add ec97860_2686_1_1255 ec97860_2686_1_1206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1705 :
    Nat :=
  Nat.add ec97860_2686_1_1266 ec97860_2686_1_1157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1706 :
    Nat :=
  ec97860_2686_1_57 ec97860_2686_1_1683

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1710 :
    Nat :=
  Nat.add ec97860_2686_1_1295 ec97860_2686_1_1157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1711 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1705

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1712 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1714 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1704

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1716 :
    Nat :=
  Nat.add ec97860_2686_1_1274 ec97860_2686_1_1224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1717 :
    Nat :=
  Nat.add ec97860_2686_1_1307 ec97860_2686_1_1157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1718 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1710

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1724 :
    Nat :=
  ec97860_2686_1_22 ec97860_2686_1_1717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1726 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1716

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1728 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) ec97860_2686_1_905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.mul (Nat.succ (nat_lit 19)) ec97860_2686_1_905) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1559 I A C ec97860_2686_1_905 Bool.false (nat_lit 19)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1729 :
    Nat :=
  Nat.add ec97860_2686_1_1271 ec97860_2686_1_1290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1732 :
    Nat :=
  Nat.add ec97860_2686_1_1036 ec97860_2686_1_1534

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1735 :
    Nat :=
  Nat.add ec97860_2686_1_1569 ec97860_2686_1_958

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1737 :
    Nat :=
  Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1745 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1737

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1746 :
    Nat :=
  ec97860_2686_1_57 ec97860_2686_1_1735

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1747 :
    Nat :=
  Nat.add ec97860_2686_1_1080 ec97860_2686_1_1561

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 ec97860_2686_1_151 ec97860_2686_1_742 :=
  ec97860_2686_1_1156 ec97860_2686_1_151 ec97860_2686_1_94 ec97860_2686_1_742 ec97860_2686_1_1148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1749 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_1745

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1750 :
    Nat :=
  Nat.add ec97860_2686_1_1322 ec97860_2686_1_1305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1752 :
    Nat :=
  Nat.add ec97860_2686_1_863 ec97860_2686_1_1646

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1754 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1755 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_220 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1756 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1752

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1757 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1758 :
    Nat :=
  ec97860_2686_1_22 ec97860_2686_1_1750

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1759 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_220 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1762 :
    Nat :=
  Nat.add ec97860_2686_1_1613 ec97860_2686_1_1048

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1764 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1761 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1761 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1761 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1766 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1761 I A ec_h0 ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1761 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1761 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1769 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1772 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1773 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1774 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_325 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1775 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1772 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1776 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1772 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1778 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1772 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1780 :
    Nat :=
  Nat.add ec97860_2686_1_1600 ec97860_2686_1_1159

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1421 ec97860_2686_1_874 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1421 ec97860_2686_1_950 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1421 (Nat.add ec97860_2686_1_874 ec97860_2686_1_950) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1421 ec97860_2686_1_874 ec97860_2686_1_950 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1782 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) ec97860_2686_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) ec97860_2686_1_955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.add ec97860_2686_1_913 ec97860_2686_1_955) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1384 n) ec97860_2686_1_913 ec97860_2686_1_955 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1785 :
    Nat :=
  Nat.add ec97860_2686_1_1223 ec97860_2686_1_1586

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1422 ec97860_2686_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1422 ec97860_2686_1_955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1422 (Nat.add ec97860_2686_1_913 ec97860_2686_1_955) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1422 ec97860_2686_1_913 ec97860_2686_1_955 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1787 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1780

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1788 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 ec97860_2686_1_11 ec97860_2686_1_378 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 ec97860_2686_1_11 ec97860_2686_1_783 ec97860_2686_1_378 ec97860_2686_1_1212

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1789 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 ec97860_2686_1_69 ec97860_2686_1_544 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 ec97860_2686_1_69 ec97860_2686_1_757 ec97860_2686_1_544 ec97860_2686_1_1219

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1790 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) ec97860_2686_1_854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) ec97860_2686_1_951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1512 n I A C) ec97860_2686_1_854 ec97860_2686_1_951 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1791 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1785

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1792 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_365 (ec97860_2686_1_1767 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1793 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_360 (ec97860_2686_1_1767 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1794 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_335 (ec97860_2686_1_1767 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1795 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_223 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_392 (ec97860_2686_1_1767 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1796 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_319 (ec97860_2686_1_1767 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1797 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_992 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1331 n) ec97860_2686_1_992 ec97860_2686_1_1000 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1799 :
    Nat :=
  Nat.add ec97860_2686_1_1558 ec97860_2686_1_1324

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1801 :
    Nat :=
  ec97860_2686_1_22 ec97860_2686_1_1799

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1803 :
    Nat :=
  Nat.add ec97860_2686_1_1187 ec97860_2686_1_1670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1805 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1803

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1808 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) ec97860_2686_1_147 (ec97860_2686_1_837 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1267 I A C ec97860_2686_1_147 ec97860_2686_1_234 (ec97860_2686_1_837 I A C) (ec97860_2686_1_1269 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1809 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) ec97860_2686_1_989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) ec97860_2686_1_987 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_989 ec97860_2686_1_987) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1552 I A C) ec97860_2686_1_989 ec97860_2686_1_987 Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1810 :
    Nat :=
  Nat.add ec97860_2686_1_1520 ec97860_2686_1_1573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1812 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1822 :
    Nat :=
  Nat.add ec97860_2686_1_1242 ec97860_2686_1_1729

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1824 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1822

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1825 :
    Nat :=
  Nat.add ec97860_2686_1_1640 ec97860_2686_1_1567

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1829 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 ec97860_2686_1_182 ec97860_2686_1_1024 :=
  ec97860_2686_1_1341 ec97860_2686_1_182 ec97860_2686_1_94 ec97860_2686_1_1024 ec97860_2686_1_1335

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1830 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1831 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1833 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_387 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1834 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 ec97860_2686_1_182 ec97860_2686_1_1009 :=
  ec97860_2686_1_1332 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1009 ec97860_2686_1_1339

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1836 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1840 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1831 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1842 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1831 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1844 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1831 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1846 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) ec97860_2686_1_102 (ec97860_2686_1_1125 n) :=
  fun (n : Real) ↦ ec97860_2686_1_1344 n ec97860_2686_1_102 (ec97860_2686_1_37 n) (ec97860_2686_1_1125 n) (ec97860_2686_1_1336 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1847 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) ec97860_2686_1_110 (ec97860_2686_1_1122 n) :=
  fun (n : Real) ↦ ec97860_2686_1_1338 n ec97860_2686_1_110 (ec97860_2686_1_37 n) (ec97860_2686_1_1122 n) (ec97860_2686_1_1362 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1850 :
    Nat :=
  Nat.add ec97860_2686_1_1564 ec97860_2686_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1851 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) ec97860_2686_1_136 ec97860_2686_1_1145 :=
  fun (n : Real) ↦ ec97860_2686_1_1393 n ec97860_2686_1_136 (ec97860_2686_1_37 n) ec97860_2686_1_1145 (ec97860_2686_1_1398 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1852 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 ec97860_2686_1_33 ec97860_2686_1_350 :=
  ec97860_2686_1_1156 ec97860_2686_1_33 ec97860_2686_1_83 ec97860_2686_1_350 ec97860_2686_1_1748

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1853 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) ec97860_2686_1_136 (ec97860_2686_1_759 n) :=
  fun (n : Real) ↦ ec97860_2686_1_1372 n ec97860_2686_1_136 ec97860_2686_1_790 (ec97860_2686_1_759 n) (ec97860_2686_1_1395 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1856 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 ec97860_2686_1_105 ec97860_2686_1_1131 :=
  ec97860_2686_1_1443 ec97860_2686_1_105 ec97860_2686_1_83 ec97860_2686_1_1131 ec97860_2686_1_1452

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1857 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 ec97860_2686_1_136 ec97860_2686_1_779 :=
  ec97860_2686_1_1453 ec97860_2686_1_136 ec97860_2686_1_790 ec97860_2686_1_779 ec97860_2686_1_1458

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1858 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 ec97860_2686_1_105 ec97860_2686_1_776 :=
  ec97860_2686_1_1431 ec97860_2686_1_105 ec97860_2686_1_783 ec97860_2686_1_776 ec97860_2686_1_1450

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1860 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 ec97860_2686_1_136 ec97860_2686_1_1145 :=
  ec97860_2686_1_1434 ec97860_2686_1_136 ec97860_2686_1_94 ec97860_2686_1_1145 ec97860_2686_1_1432

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1863 :
    Nat :=
  ec97860_2686_1_1749 ec97860_2686_1_1504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1865 :
    Nat :=
  Nat.add ec97860_2686_1_1641 ec97860_2686_1_1689

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1871 :
    Nat :=
  Nat.add ec97860_2686_1_1712 ec97860_2686_1_1638

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1873 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) ec97860_2686_1_120 (ec97860_2686_1_1120 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1495 I A C ec97860_2686_1_120 ec97860_2686_1_234 (ec97860_2686_1_1120 I A C) (ec97860_2686_1_1498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1876 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) ec97860_2686_1_68 (ec97860_2686_1_850 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) ec97860_2686_1_68 (ec97860_2686_1_842 I A C) (ec97860_2686_1_850 I A ec_h0 ec_h2) (ec97860_2686_1_1490 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1877 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) ec97860_2686_1_115 (ec97860_2686_1_1116 n) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1509 n I A C ec97860_2686_1_115 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1116 n) (ec97860_2686_1_1506 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1878 :
    Nat :=
  Nat.add ec97860_2686_1_1660 ec97860_2686_1_1714

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1879 :
    Nat :=
  Nat.add ec97860_2686_1_1609 ec97860_2686_1_1732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1882 :
    Nat :=
  Nat.add ec97860_2686_1_1662 ec97860_2686_1_1726

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1885 :
    Nat :=
  Nat.add ec97860_2686_1_1724 ec97860_2686_1_1676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1886 :
    Nat :=
  Nat.add ec97860_2686_1_1580 ec97860_2686_1_1756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1887 :
    Nat :=
  Nat.add ec97860_2686_1_1612 ec97860_2686_1_1747

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1889 :
    Nat :=
  Nat.add ec97860_2686_1_1711 ec97860_2686_1_1718

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1892 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) ec97860_2686_1_129 (ec97860_2686_1_1214 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1553 I A C ec97860_2686_1_129 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1214 I A C) (ec97860_2686_1_1548 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1894 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) ec97860_2686_1_21 ec97860_2686_1_550 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1267 I A C ec97860_2686_1_21 (ec97860_2686_1_204 I A C) ec97860_2686_1_550 (ec97860_2686_1_1808 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1896 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) ec97860_2686_1_153 (ec97860_2686_1_1077 n) :=
  fun (n : Real) ↦ ec97860_2686_1_1582 n ec97860_2686_1_153 (ec97860_2686_1_766 n) (ec97860_2686_1_1077 n) (ec97860_2686_1_1583 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1898 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) ec97860_2686_1_141 (ec97860_2686_1_1079 n) :=
  fun (n : Real) ↦ ec97860_2686_1_1578 n ec97860_2686_1_141 (ec97860_2686_1_766 n) (ec97860_2686_1_1079 n) (ec97860_2686_1_1581 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1905 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) ec97860_2686_1_125 (ec97860_2686_1_1310 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1615 I A ec_h0 ec_h2 ec97860_2686_1_125 ec97860_2686_1_283 (ec97860_2686_1_1310 I A ec_h0 ec_h2) (ec97860_2686_1_1621 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1910 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n) ec97860_2686_1_18 ec97860_2686_1_448 :=
  fun (n : Real) ↦ ec97860_2686_1_1372 n ec97860_2686_1_18 (ec97860_2686_1_37 n) ec97860_2686_1_448 (ec97860_2686_1_1853 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1912 :
    Nat :=
  Nat.add ec97860_2686_1_1758 ec97860_2686_1_1801

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1913 :
    Nat :=
  Nat.add ec97860_2686_1_1563 ec97860_2686_1_1865

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1915 :
    Nat :=
  Nat.add ec97860_2686_1_1787 ec97860_2686_1_1791

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1917 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1288 ec97860_2686_1_56 ec97860_2686_1_459 :=
  ec97860_2686_1_1431 ec97860_2686_1_56 ec97860_2686_1_83 ec97860_2686_1_459 ec97860_2686_1_1858

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1919 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285 ec97860_2686_1_18 ec97860_2686_1_448 :=
  ec97860_2686_1_1453 ec97860_2686_1_18 ec97860_2686_1_94 ec97860_2686_1_448 ec97860_2686_1_1857

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1920 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 ec97860_2686_1_103 ec97860_2686_1_764 :=
  ec97860_2686_1_1341 ec97860_2686_1_103 ec97860_2686_1_83 ec97860_2686_1_764 ec97860_2686_1_1829

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1921 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 ec97860_2686_1_103 ec97860_2686_1_774 :=
  ec97860_2686_1_1332 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_774 ec97860_2686_1_1834

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1925 :
    Nat :=
  ec97860_2686_1_1749 ec97860_2686_1_1810

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1929 :
    Nat :=
  Nat.add ec97860_2686_1_1523 ec97860_2686_1_1882

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1931 :
    Nat :=
  Nat.add ec97860_2686_1_1535 ec97860_2686_1_1882

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1932 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) ec97860_2686_1_24 ec97860_2686_1_500 :=
  fun (n : Real) ↦ ec97860_2686_1_1344 n ec97860_2686_1_24 (ec97860_2686_1_766 n) ec97860_2686_1_500 (ec97860_2686_1_1846 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1933 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) ec97860_2686_1_12 ec97860_2686_1_525 :=
  fun (n : Real) ↦ ec97860_2686_1_1338 n ec97860_2686_1_12 (ec97860_2686_1_766 n) ec97860_2686_1_525 (ec97860_2686_1_1847 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1937 :
    Nat :=
  Nat.add ec97860_2686_1_1648 ec97860_2686_1_1863

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1938 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1275 n) ec97860_2686_1_18 ec97860_2686_1_448 :=
  fun (n : Real) ↦ ec97860_2686_1_1393 n ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 (ec97860_2686_1_1851 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1941 :
    Nat :=
  Nat.add ec97860_2686_1_1574 ec97860_2686_1_1885

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1942 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1289 ec97860_2686_1_56 ec97860_2686_1_459 :=
  ec97860_2686_1_1443 ec97860_2686_1_56 ec97860_2686_1_783 ec97860_2686_1_459 ec97860_2686_1_1856

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1943 :
    Nat :=
  Nat.add ec97860_2686_1_1661 ec97860_2686_1_1871

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1944 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279 ec97860_2686_1_18 ec97860_2686_1_448 :=
  ec97860_2686_1_1434 ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 ec97860_2686_1_1860

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1949 :
    Nat :=
  Nat.add ec97860_2686_1_1746 ec97860_2686_1_1850

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1951 :
    Nat :=
  Nat.add ec97860_2686_1_1680 ec97860_2686_1_1886

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1958 :
    Nat :=
  Nat.add ec97860_2686_1_1824 ec97860_2686_1_1805

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1998 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) ec97860_2686_1_29 ec97860_2686_1_547 :=
  fun (n : Real) ↦ ec97860_2686_1_1578 n ec97860_2686_1_29 (ec97860_2686_1_743 n) ec97860_2686_1_547 (ec97860_2686_1_1898 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1999 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) ec97860_2686_1_63 ec97860_2686_1_512 :=
  fun (n : Real) ↦ ec97860_2686_1_1582 n ec97860_2686_1_63 (ec97860_2686_1_743 n) ec97860_2686_1_512 (ec97860_2686_1_1896 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2008 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235 ec97860_2686_1_51 ec97860_2686_1_509 :=
  ec97860_2686_1_1332 ec97860_2686_1_51 ec97860_2686_1_94 ec97860_2686_1_509 ec97860_2686_1_1921

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2012 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236 ec97860_2686_1_51 ec97860_2686_1_509 :=
  ec97860_2686_1_1341 ec97860_2686_1_51 ec97860_2686_1_85 ec97860_2686_1_509 ec97860_2686_1_1920

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2021 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_209 ec97860_2686_1_1316 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1769 I A ec_h0 ec_h2 ec97860_2686_1_209 (ec97860_2686_1_1150 I A ec_h0 ec_h2) ec97860_2686_1_1316 (ec97860_2686_1_1773 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2024 :
    Nat :=
  Nat.add ec97860_2686_1_1689 ec97860_2686_1_1915

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2041 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) ec97860_2686_1_120 (ec97860_2686_1_1327 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1793 I A ec_h0 ec_h2 ec97860_2686_1_120 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1327 I A ec_h0 ec_h2) (ec97860_2686_1_1794 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2043 :
    Nat :=
  Nat.add ec97860_2686_1_1762 ec97860_2686_1_1929

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2079 :
    Nat :=
  Nat.add ec97860_2686_1_1825 ec97860_2686_1_1931

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2082 :
    Nat :=
  Nat.add ec97860_2686_1_1878 ec97860_2686_1_1912

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2085 :
    Nat :=
  Nat.add ec97860_2686_1_1879 ec97860_2686_1_1943

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2088 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_218 (ec97860_2686_1_1725 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1836 I A ec_h0 ec_h2 ec97860_2686_1_218 (ec97860_2686_1_1150 I A ec_h0 ec_h2) (ec97860_2686_1_1725 I A ec_h0 ec_h2) (ec97860_2686_1_1830 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2090 :
    Nat :=
  Nat.add ec97860_2686_1_1889 ec97860_2686_1_1958

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2092 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_104 ec97860_2686_1_845 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1769 I A ec_h0 ec_h2 ec97860_2686_1_104 ec97860_2686_1_783 ec97860_2686_1_845 (ec97860_2686_1_2021 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2093 :
    Nat :=
  Nat.add ec97860_2686_1_1937 ec97860_2686_1_1913

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2097 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) ec97860_2686_1_50 (ec97860_2686_1_1197 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1793 I A ec_h0 ec_h2 ec97860_2686_1_50 ec97860_2686_1_283 (ec97860_2686_1_1197 I A ec_h0 ec_h2) (ec97860_2686_1_2041 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2098 :
    Nat :=
  Nat.add ec97860_2686_1_1949 ec97860_2686_1_1951

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2100 :
    Nat :=
  Nat.add ec97860_2686_1_1925 ec97860_2686_1_2024

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2101 :
    Nat :=
  Nat.add ec97860_2686_1_1887 ec97860_2686_1_2082

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2103 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_0 ec97860_2686_1_516 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1769 I A ec_h0 ec_h2 ec97860_2686_1_0 ec97860_2686_1_305 ec97860_2686_1_516 (ec97860_2686_1_2092 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1421 (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_886) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1421 ec97860_2686_1_886 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1421 ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_466 ec97860_2686_1_625 (ec97860_2686_1_1439 ec97860_2686_1_18 ec97860_2686_1_94 ec97860_2686_1_448 ec97860_2686_1_1857) (ec97860_2686_1_1424 ec97860_2686_1_136 ec97860_2686_1_790 ec97860_2686_1_779 ec97860_2686_1_1458) ec97860_2686_1_896)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1422 (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_855) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1422 ec97860_2686_1_855 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1422 ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_602 ec97860_2686_1_453 (ec97860_2686_1_1440 ec97860_2686_1_136 ec97860_2686_1_94 ec97860_2686_1_1145 ec97860_2686_1_1432) (ec97860_2686_1_1435 ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 ec97860_2686_1_1860) ec97860_2686_1_896)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2107 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_916) Bool.false :=
  fun (n : Real) ↦ ec97860_2686_1_1383 n ec97860_2686_1_916 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1331 n) (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_685 ec97860_2686_1_467 (ec97860_2686_1_1413 n (ec97860_2686_1_37 n) ec97860_2686_1_607 (nat_lit 10) (ec97860_2686_1_1364 n ec97860_2686_1_110 (ec97860_2686_1_37 n) (ec97860_2686_1_1122 n) (ec97860_2686_1_1362 n))) (ec97860_2686_1_1352 n ec97860_2686_1_12 (ec97860_2686_1_766 n) ec97860_2686_1_525 (ec97860_2686_1_1847 n)) (ec97860_2686_1_564 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2108 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_133 ec97860_2686_1_1140 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1836 I A ec_h0 ec_h2 ec97860_2686_1_133 (ec97860_2686_1_1299 I A ec_h0 ec_h2) ec97860_2686_1_1140 (ec97860_2686_1_2088 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2110 :
    Nat :=
  Nat.add ec97860_2686_1_1941 ec97860_2686_1_2090

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2125 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_7 ec97860_2686_1_484 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1836 I A ec_h0 ec_h2 ec97860_2686_1_7 ec97860_2686_1_783 ec97860_2686_1_484 (ec97860_2686_1_2108 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2554 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1620 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1620 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1630 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2557 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1842 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2565 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1773 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2566 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1844 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2567 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1831 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1840 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2571 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1794 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2581 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_104 ec97860_2686_1_845 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2092 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2583 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1830 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2584 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1621 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2588 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1479 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1479 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1479 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1501 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2592 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1480 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2593 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1778 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2595 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) ec97860_2686_1_218 (ec97860_2686_1_1725 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2088 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2601 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1775 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2602 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1776 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2603 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1620 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1627 I A ec_h0 ec_h2

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


