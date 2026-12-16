-- Prove2me | Definitions.hex_8c.hex_be.Def_OAIQ844VE148
-- name    : OAIQ844VE148
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:53:53.58047+00:00
-- url     : https://prove2.me/theorems/8cbe6aa2-2be5-53b8-a2ff-ee506b3f58bd
-- title:
--   Definitions bundle OAIQ844VE148 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 416 declarations of OpenAI's Lean: 160 definitions and 256 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_14`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_39`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_53`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_7`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_301` and 120 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE128`, `OAIQ844VE129`, `OAIQ844VE130`, `OAIQ844VE131`, `OAIQ844VE133` and `OAIQ844VE137` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE170`, `OAIQ844VE171`, `OAIQ844VE172`, `OAIQ844VE173`, `OAIQ844VE174` and `OAIQ844VE175`.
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b5.hex_23.Def_OAIQ844VE128
import Definitions.hex_2e.hex_84.Def_OAIQ844VE129
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_de.hex_25.Def_OAIQ844VE131
import Definitions.hex_73.hex_78.Def_OAIQ844VE133
import Definitions.hex_1a.hex_7f.Def_OAIQ844VE137

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec76064_3062_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_143 :
    Nat :=
  ec76064_3062_1_122 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_152 :
    Nat :=
  ec76064_3062_1_127 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_155 :
    Nat :=
  ec76064_3062_1_128 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_157 :
    Nat :=
  ec76064_3062_1_132 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_148

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_148

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_147

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_147

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_194 :
    Nat :=
  ec76064_3062_1_122 ec76064_3062_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_196 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_198 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_152

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_200 :
    Nat :=
  ec76064_3062_1_177 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_212 :
    Nat :=
  ec76064_3062_1_128 ec76064_3062_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_215 :
    Nat :=
  ec76064_3062_1_168 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_217 :
    Nat :=
  ec76064_3062_1_181 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_219 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_3062_1_157

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_220 :
    Nat :=
  ec76064_3062_1_180 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_222 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_191

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_191

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_232 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_242 :
    Nat :=
  ec76064_3062_1_181 ec76064_3062_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_243 :
    Nat :=
  ec76064_3062_1_230 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_249 :
    Nat :=
  ec76064_3062_1_177 ec76064_3062_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_252 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_3062_1_200

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_255 :
    Nat :=
  ec76064_3062_1_222 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_256 :
    Nat :=
  ec76064_3062_1_180 ec76064_3062_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_260 :
    Nat :=
  ec76064_3062_1_168 ec76064_3062_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_263 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_3062_1_220

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_278 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec76064_3062_1_196

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_292 :
    Nat :=
  ec76064_3062_1_181 ec76064_3062_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_294 :
    Nat :=
  ec76064_3062_1_180 ec76064_3062_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_297 :
    Nat :=
  Nat.add ec76064_3062_1_256 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_298 :
    Nat :=
  ec76064_3062_1_222 ec76064_3062_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_304 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_3062_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_309 :
    Nat :=
  ec76064_3062_1_168 ec76064_3062_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_310 :
    Nat :=
  ec76064_3062_1_177 ec76064_3062_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_315 :
    Nat :=
  ec76064_3062_1_230 ec76064_3062_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3399)) ec76064_3062_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_324 :
    Nat :=
  Nat.mul (nat_lit 297) ec76064_3062_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_325 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_3062_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_326 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_3062_1_292

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_327 :
    Nat :=
  ec76064_3062_1_222 ec76064_3062_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_332 :
    Nat :=
  ec76064_3062_1_230 ec76064_3062_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_333 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_3062_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_339 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_297

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_345 :
    Nat :=
  ec76064_3062_1_222 ec76064_3062_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_348 :
    Nat :=
  Nat.add ec76064_3062_1_155 ec76064_3062_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_350 :
    Nat :=
  ec76064_3062_1_230 ec76064_3062_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_371 :
    Nat :=
  Nat.add ec76064_3062_1_219 ec76064_3062_1_194

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_377 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_3062_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_421 :
    Nat :=
  Nat.add ec76064_3062_1_260 ec76064_3062_1_310

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_432 :
    Nat :=
  Nat.add ec76064_3062_1_325 ec76064_3062_1_252

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_433 :
    Nat :=
  Nat.add ec76064_3062_1_263 ec76064_3062_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_440 :
    Nat :=
  Nat.add ec76064_3062_1_333 ec76064_3062_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_446 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec76064_3062_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_450 :
    Nat :=
  Nat.add ec76064_3062_1_324 ec76064_3062_1_304

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_457 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec76064_3062_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_462 :
    Nat :=
  Nat.add ec76064_3062_1_377 ec76064_3062_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_468 :
    Nat :=
  Nat.add ec76064_3062_1_298 ec76064_3062_1_350

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_483 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_468

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_492 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_494 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_500 :
    Nat :=
  ec76064_3062_1_494 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_510 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_500

omit [Fintype I] in
theorem ec76064_3062_1_525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488

omit [Fintype I] in
theorem ec76064_3062_1_527 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 ec76064_3062_1_105 ec76064_3062_1_488 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488

omit [Fintype I] in
theorem ec76064_3062_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_535 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_546 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_553 :
    Nat :=
  Nat.add ec76064_3062_1_316 ec76064_3062_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_561 :
    Nat :=
  Nat.add ec76064_3062_1_460 ec76064_3062_1_339

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_564 :
    Nat :=
  Nat.add ec76064_3062_1_462 ec76064_3062_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_579 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_564

omit [Fintype I] in
theorem ec76064_3062_1_599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539

omit [Fintype I] in
theorem ec76064_3062_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 ec76064_3062_1_191 ec76064_3062_1_539 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539

omit [Fintype I] in
theorem ec76064_3062_1_603 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) ec76064_3062_1_147 (ec76064_3062_1_554 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)

omit [Fintype I] in
theorem ec76064_3062_1_606 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)

omit [Fintype I] in
theorem ec76064_3062_1_607 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_147 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)

omit [Fintype I] in
theorem ec76064_3062_1_608 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_191 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539

omit [Fintype I] in
theorem ec76064_3062_1_611 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_147 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)

omit [Fintype I] in
theorem ec76064_3062_1_613 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_191 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539

omit [Fintype I] in
theorem ec76064_3062_1_616 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_160 d) :=
  fun (K : Real) ↦ ec76064_3062_1_206 (ec76064_3062_1_567 K)

omit [Fintype I] in
theorem ec76064_3062_1_617 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_3062_1_605

omit [Fintype I] in
theorem ec76064_3062_1_618 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_615 K)

omit [Fintype I] in
theorem ec76064_3062_1_622 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_615 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_615 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_615 K)

omit [Fintype I] in
theorem ec76064_3062_1_623 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_3062_1_605

omit [Fintype I] in
theorem ec76064_3062_1_624 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_3062_1_605

omit [Fintype I] in
theorem ec76064_3062_1_628 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_615 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_615 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_3062_1_615 K)

omit [Fintype I] in
theorem ec76064_3062_1_630 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_3062_1_615 K)

omit [Fintype I] in
theorem ec76064_3062_1_632 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_605 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_3062_1_605

omit [Fintype I] in
theorem ec76064_3062_1_633 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_160 d) :=
  fun (K : Real) ↦ ec76064_3062_1_195 (ec76064_3062_1_567 K)

omit [Fintype I] in
theorem ec76064_3062_1_634 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_3062_1_605

omit [Fintype I] in
theorem ec76064_3062_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 ec76064_3062_1_148 ec76064_3062_1_572 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572

omit [Fintype I] in
theorem ec76064_3062_1_639 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572

omit [Fintype I] in
theorem ec76064_3062_1_640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_160 d) :=
  ec76064_3062_1_195 ec76064_3062_1_569

omit [Fintype I] in
theorem ec76064_3062_1_644 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_627 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_3062_1_627 K)

omit [Fintype I] in
theorem ec76064_3062_1_647 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572

omit [Fintype I] in
theorem ec76064_3062_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572

omit [Fintype I] in
theorem ec76064_3062_1_650 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_627 K)

omit [Fintype I] in
theorem ec76064_3062_1_651 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_627 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_3062_1_627 K)

omit [Fintype I] in
theorem ec76064_3062_1_652 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_160 d) :=
  ec76064_3062_1_206 ec76064_3062_1_569

omit [Fintype I] in
theorem ec76064_3062_1_653 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_3062_1_645

omit [Fintype I] in
theorem ec76064_3062_1_654 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_3062_1_636

omit [Fintype I] in
theorem ec76064_3062_1_655 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_3062_1_636

omit [Fintype I] in
theorem ec76064_3062_1_656 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_645 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_3062_1_645

omit [Fintype I] in
theorem ec76064_3062_1_657 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_3062_1_636 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_3062_1_636 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_3062_1_636

omit [Fintype I] in
theorem ec76064_3062_1_665 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_84 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)

omit [Fintype I] in
theorem ec76064_3062_1_666 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_84 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)

omit [Fintype I] in
theorem ec76064_3062_1_668 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) ec76064_3062_1_84 (ec76064_3062_1_592 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)

omit [Fintype I] in
theorem ec76064_3062_1_672 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_669 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_669 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_676 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_729 :
    Nat :=
  Nat.add ec76064_3062_1_450 ec76064_3062_1_579

omit [Fintype I] in
theorem ec76064_3062_1_788 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 ec76064_3062_1_48 ec76064_3062_1_264 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 ec76064_3062_1_48 ec76064_3062_1_376 ec76064_3062_1_264 ec76064_3062_1_527

omit [Fintype I] in
theorem ec76064_3062_1_827 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 ec76064_3062_1_144 ec76064_3062_1_469 :=
  ec76064_3062_1_599 ec76064_3062_1_144 ec76064_3062_1_81 ec76064_3062_1_469 ec76064_3062_1_600

omit [Fintype I] in
theorem ec76064_3062_1_829 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) ec76064_3062_1_114 (ec76064_3062_1_493 K) :=
  fun (K : Real) ↦ ec76064_3062_1_606 K ec76064_3062_1_114 (ec76064_3062_1_40 K) (ec76064_3062_1_493 K) (ec76064_3062_1_603 K)

omit [Fintype I] in
theorem ec76064_3062_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 ec76064_3062_1_110 ec76064_3062_1_380 :=
  ec76064_3062_1_639 ec76064_3062_1_110 ec76064_3062_1_393 ec76064_3062_1_380 ec76064_3062_1_638

omit [Fintype I] in
theorem ec76064_3062_1_840 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) ec76064_3062_1_13 (ec76064_3062_1_443 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) ec76064_3062_1_13 (ec76064_3062_1_381 K) (ec76064_3062_1_443 K) (ec76064_3062_1_668 K)

omit [Fintype I] in
theorem ec76064_3062_1_878 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 ec76064_3062_1_0 ec76064_3062_1_208 :=
  ec76064_3062_1_639 ec76064_3062_1_0 ec76064_3062_1_123 ec76064_3062_1_208 ec76064_3062_1_837

omit [Fintype I] in
theorem ec76064_3062_1_880 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 ec76064_3062_1_87 ec76064_3062_1_382 :=
  ec76064_3062_1_599 ec76064_3062_1_87 ec76064_3062_1_74 ec76064_3062_1_382 ec76064_3062_1_827

omit [Fintype I] in
theorem ec76064_3062_1_881 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) ec76064_3062_1_8 ec76064_3062_1_238 :=
  fun (K : Real) ↦ ec76064_3062_1_606 K ec76064_3062_1_8 (ec76064_3062_1_381 K) ec76064_3062_1_238 (ec76064_3062_1_829 K)

omit [Fintype I] in
theorem ec76064_3062_1_890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 ec76064_3062_1_21 ec76064_3062_1_189 :=
  ec76064_3062_1_599 ec76064_3062_1_21 ec76064_3062_1_123 ec76064_3062_1_189 ec76064_3062_1_880

omit [Fintype I] in
theorem ec76064_3062_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_191 ec76064_3062_1_21) :=
  ec76064_3062_1_608 ec76064_3062_1_21 ec76064_3062_1_123 ec76064_3062_1_189 ec76064_3062_1_880

omit [Fintype I] in
theorem ec76064_3062_1_922 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 d) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)

omit [Fintype I] in
theorem ec76064_3062_1_924 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) d t :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)

omit [Fintype I] in
theorem ec76064_3062_1_925 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_484 (ec76064_3062_1_919 m K) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)

omit [Fintype I] in
theorem ec76064_3062_1_929 :
    ∀ (m : Nat) (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ n) k) s :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_936 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) Bool.true :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_963 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_376 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488 (Nat.add ec76064_3062_1_278 ec76064_3062_1_371) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_376 (nat_lit 0) (ec76064_3062_1_132 ec76064_3062_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_3062_1_523) (ec76064_3062_1_530 ec76064_3062_1_48 ec76064_3062_1_376 ec76064_3062_1_264 ec76064_3062_1_527) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_3062_1_523 ec76064_3062_1_278 ec76064_3062_1_371 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_3062_1_523 ec76064_3062_1_196 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_3062_1_523 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 (nat_lit 0) ec76064_3062_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_3062_1_523) (ec76064_3062_1_525 (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_3062_1_788) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_3062_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_3062_1_123) ec76064_3062_1_376 ec76064_3062_1_219 ec76064_3062_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_3062_1_523 ec76064_3062_1_123 ec76064_3062_1_157 (nat_lit 10) (ec76064_3062_1_530 (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_3062_1_788)) (ec76064_3062_1_525 ec76064_3062_1_48 ec76064_3062_1_376 ec76064_3062_1_264 ec76064_3062_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_3062_1_376 ec76064_3062_1_123 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_3062_1_964 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_3062_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec76064_3062_1_376 K hK ec76064_3062_1_963

omit [Fintype I] in
theorem ec76064_3062_1_974 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_480 (ec76064_3062_1_916 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_480 ec76064_3062_1_75 (ec76064_3062_1_916 m K) (ec76064_3062_1_925 m K)

omit [Fintype I] in
theorem ec76064_3062_1_978 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_463 (ec76064_3062_1_914 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_463 ec76064_3062_1_78 (ec76064_3062_1_914 m K) (ec76064_3062_1_974 m K)

omit [Fintype I] in
theorem ec76064_3062_1_986 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_452 (ec76064_3062_1_911 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_452 ec76064_3062_1_81 (ec76064_3062_1_911 m K) (ec76064_3062_1_978 m K)

omit [Fintype I] in
theorem ec76064_3062_1_987 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_435 (ec76064_3062_1_908 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_435 ec76064_3062_1_74 (ec76064_3062_1_908 m K) (ec76064_3062_1_986 m K)

omit [Fintype I] in
theorem ec76064_3062_1_989 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_420 (ec76064_3062_1_903 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_420 (ec76064_3062_1_710 m K) (ec76064_3062_1_903 m K) (ec76064_3062_1_987 m K)

omit [Fintype I] in
theorem ec76064_3062_1_991 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_410 (ec76064_3062_1_899 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_410 (ec76064_3062_1_456 m) (ec76064_3062_1_899 m K) (ec76064_3062_1_989 m K)

omit [Fintype I] in
theorem ec76064_3062_1_992 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_391 (ec76064_3062_1_893 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_391 ec76064_3062_1_389 (ec76064_3062_1_893 m K) (ec76064_3062_1_991 m K)

omit [Fintype I] in
theorem ec76064_3062_1_998 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_368 (ec76064_3062_1_886 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_368 (ec76064_3062_1_470 m K) (ec76064_3062_1_886 m K) (ec76064_3062_1_992 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1008 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_349 (ec76064_3062_1_874 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_349 (ec76064_3062_1_381 K) (ec76064_3062_1_874 m K) (ec76064_3062_1_998 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1012 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_627 K) (Nat.add ec76064_3062_1_439 ec76064_3062_1_442) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_627 K) ec76064_3062_1_439 ec76064_3062_1_442 Bool.false Bool.false (ec76064_3062_1_644 K ec76064_3062_1_176 ec76064_3062_1_406 ec76064_3062_1_245 ec76064_3062_1_335 (ec76064_3062_1_651 K ec76064_3062_1_123 ec76064_3062_1_216 (nat_lit 425) (ec76064_3062_1_633 K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec76064_3062_1_876 K))) (ec76064_3062_1_650 K ec76064_3062_1_389 ec76064_3062_1_305 (nat_lit 128) (ec76064_3062_1_616 K ec76064_3062_1_91 ec76064_3062_1_389 (ec76064_3062_1_367 K) (ec76064_3062_1_631 K))) (ec76064_3062_1_211 ec76064_3062_1_569 ec76064_3062_1_620 ec76064_3062_1_176 ec76064_3062_1_406 ec76064_3062_1_236 ec76064_3062_1_303 (ec76064_3062_1_656 ec76064_3062_1_123 ec76064_3062_1_209 (nat_lit 425) (ec76064_3062_1_652 (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec76064_3062_1_884)) (ec76064_3062_1_653 ec76064_3062_1_389 ec76064_3062_1_240 (nat_lit 128) (ec76064_3062_1_640 ec76064_3062_1_28 ec76064_3062_1_389 ec76064_3062_1_237 ec76064_3062_1_836)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_3062_1_645 ec76064_3062_1_439 ec76064_3062_1_442 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_3062_1_645 ec76064_3062_1_176 ec76064_3062_1_120 ec76064_3062_1_245 ec76064_3062_1_335 (ec76064_3062_1_653 ec76064_3062_1_123 ec76064_3062_1_216 (nat_lit 425) (ec76064_3062_1_640 (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec76064_3062_1_884)) (ec76064_3062_1_656 ec76064_3062_1_74 ec76064_3062_1_305 (nat_lit 128) (ec76064_3062_1_652 ec76064_3062_1_91 ec76064_3062_1_74 ec76064_3062_1_499 ec76064_3062_1_642)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539 (Nat.add ec76064_3062_1_483 ec76064_3062_1_729) ec76064_3062_1_176 ec76064_3062_1_120 (Nat.mul (nat_lit 425) ec76064_3062_1_315) (Nat.mul (nat_lit 128) ec76064_3062_1_327) (ec76064_3062_1_623 ec76064_3062_1_123 ec76064_3062_1_315 (nat_lit 425) (ec76064_3062_1_613 ec76064_3062_1_21 ec76064_3062_1_123 ec76064_3062_1_189 ec76064_3062_1_880)) (ec76064_3062_1_634 ec76064_3062_1_74 ec76064_3062_1_327 (nat_lit 128) (ec76064_3062_1_608 ec76064_3062_1_87 ec76064_3062_1_74 ec76064_3062_1_382 ec76064_3062_1_827)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec76064_3062_1_617 ec76064_3062_1_483 ec76064_3062_1_729 Bool.false Bool.false (ec76064_3062_1_632 ec76064_3062_1_468 Bool.false (nat_lit 127) (ec76064_3062_1_624 ec76064_3062_1_123 ec76064_3062_1_81 ec76064_3062_1_298 ec76064_3062_1_350 ec76064_3062_1_891 (ec76064_3062_1_613 ec76064_3062_1_144 ec76064_3062_1_81 ec76064_3062_1_469 ec76064_3062_1_600) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec76064_3062_1_123 ec76064_3062_1_393 ec76064_3062_1_81 ec76064_3062_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_3062_1_81 ec76064_3062_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec76064_3062_1_617 ec76064_3062_1_450 ec76064_3062_1_579 Bool.false Bool.false (ec76064_3062_1_624 ec76064_3062_1_171 ec76064_3062_1_119 ec76064_3062_1_324 ec76064_3062_1_304 (ec76064_3062_1_634 ec76064_3062_1_123 ec76064_3062_1_298 (nat_lit 297) ec76064_3062_1_891) (ec76064_3062_1_623 ec76064_3062_1_75 ec76064_3062_1_243 (nat_lit 128) (ec76064_3062_1_613 (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec76064_3062_1_890)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572 (Nat.add ec76064_3062_1_446 ec76064_3062_1_432) ec76064_3062_1_171 ec76064_3062_1_119 (Nat.mul (nat_lit 297) ec76064_3062_1_249) (Nat.mul (nat_lit 128) ec76064_3062_1_215) (ec76064_3062_1_654 ec76064_3062_1_123 ec76064_3062_1_249 (nat_lit 297) (ec76064_3062_1_647 ec76064_3062_1_0 ec76064_3062_1_123 ec76064_3062_1_208 ec76064_3062_1_837)) (ec76064_3062_1_655 ec76064_3062_1_75 ec76064_3062_1_215 (nat_lit 128) (ec76064_3062_1_649 (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec76064_3062_1_878)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_3062_1_636 ec76064_3062_1_446 ec76064_3062_1_432 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_3062_1_636 ec76064_3062_1_421 Bool.false (nat_lit 593) (ec76064_3062_1_657 ec76064_3062_1_123 ec76064_3062_1_393 ec76064_3062_1_260 ec76064_3062_1_310 (ec76064_3062_1_649 ec76064_3062_1_0 ec76064_3062_1_123 ec76064_3062_1_208 ec76064_3062_1_837) (ec76064_3062_1_647 ec76064_3062_1_110 ec76064_3062_1_393 ec76064_3062_1_380 ec76064_3062_1_638) ec76064_3062_1_667)) (ec76064_3062_1_657 ec76064_3062_1_411 ec76064_3062_1_135 ec76064_3062_1_325 ec76064_3062_1_252 (ec76064_3062_1_655 ec76064_3062_1_393 ec76064_3062_1_309 (nat_lit 594) (ec76064_3062_1_649 ec76064_3062_1_110 ec76064_3062_1_393 ec76064_3062_1_380 ec76064_3062_1_638)) (ec76064_3062_1_654 ec76064_3062_1_75 ec76064_3062_1_200 (nat_lit 256) (ec76064_3062_1_647 (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec76064_3062_1_878)) ec76064_3062_1_289)))) (ec76064_3062_1_632 ec76064_3062_1_564 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_3062_1_605 ec76064_3062_1_248 ec76064_3062_1_74 ec76064_3062_1_462 ec76064_3062_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec76064_3062_1_605 ec76064_3062_1_134 ec76064_3062_1_75 ec76064_3062_1_377 ec76064_3062_1_255 (ec76064_3062_1_634 ec76064_3062_1_81 ec76064_3062_1_345 (nat_lit 1) (ec76064_3062_1_608 ec76064_3062_1_144 ec76064_3062_1_81 ec76064_3062_1_469 ec76064_3062_1_600)) (ec76064_3062_1_608 (nat_lit 1) ec76064_3062_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec76064_3062_1_890)) (ec76064_3062_1_613 ec76064_3062_1_87 ec76064_3062_1_74 ec76064_3062_1_382 ec76064_3062_1_827) ec76064_3062_1_287)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_3062_1_645 ec76064_3062_1_417 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_3062_1_645 ec76064_3062_1_74 ec76064_3062_1_389 ec76064_3062_1_306 ec76064_3062_1_233 (ec76064_3062_1_640 ec76064_3062_1_91 ec76064_3062_1_74 ec76064_3062_1_499 ec76064_3062_1_642) (ec76064_3062_1_652 ec76064_3062_1_28 ec76064_3062_1_389 ec76064_3062_1_237 ec76064_3062_1_836) ec76064_3062_1_429))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_3062_1_627 K) ec76064_3062_1_417 Bool.false (nat_lit 127) (ec76064_3062_1_644 K ec76064_3062_1_389 (ec76064_3062_1_40 K) ec76064_3062_1_306 ec76064_3062_1_233 (ec76064_3062_1_633 K ec76064_3062_1_91 ec76064_3062_1_389 (ec76064_3062_1_367 K) (ec76064_3062_1_631 K)) (ec76064_3062_1_616 K ec76064_3062_1_28 (ec76064_3062_1_40 K) ec76064_3062_1_237 (ec76064_3062_1_832 K)) (ec76064_3062_1_964 K hK)))

omit [Fintype I] in
theorem ec76064_3062_1_1016 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_321 (ec76064_3062_1_847 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_321 (ec76064_3062_1_404 K) (ec76064_3062_1_847 m K) (ec76064_3062_1_1008 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1019 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE ec76064_3062_1_176 (ec76064_3062_1_115 K) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_211 (ec76064_3062_1_567 K) ec76064_3062_1_620 ec76064_3062_1_176 (ec76064_3062_1_115 K) ec76064_3062_1_236 ec76064_3062_1_303 (ec76064_3062_1_650 K ec76064_3062_1_123 ec76064_3062_1_209 (nat_lit 425) (ec76064_3062_1_616 K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec76064_3062_1_876 K))) (ec76064_3062_1_651 K (ec76064_3062_1_40 K) ec76064_3062_1_240 (nat_lit 128) (ec76064_3062_1_633 K ec76064_3062_1_28 (ec76064_3062_1_40 K) ec76064_3062_1_237 (ec76064_3062_1_832 K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec76064_3062_1_1012 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1024 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.add ec76064_3062_1_263 ec76064_3062_1_326) Bool.false :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_3062_1_615 K) ec76064_3062_1_176 (ec76064_3062_1_115 K) ec76064_3062_1_263 ec76064_3062_1_326 (ec76064_3062_1_628 K ec76064_3062_1_123 ec76064_3062_1_220 (nat_lit 425) (ec76064_3062_1_611 K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208)) (ec76064_3062_1_881 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_615 K) (ec76064_3062_1_40 K) ec76064_3062_1_292 (nat_lit 128) (ec76064_3062_1_607 K ec76064_3062_1_114 (ec76064_3062_1_40 K) (ec76064_3062_1_493 K) (ec76064_3062_1_603 K))) (ec76064_3062_1_1019 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1027 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_302 (ec76064_3062_1_838 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_302 (ec76064_3062_1_69 m) (ec76064_3062_1_838 m K) (ec76064_3062_1_1016 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1028 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.mul (Nat.succ (nat_lit 7)) ec76064_3062_1_433) Bool.false :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_630 K ec76064_3062_1_433 Bool.false (nat_lit 7) (ec76064_3062_1_1024 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1029 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) ec76064_3062_1_339 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_615 K) (Nat.add ec76064_3062_1_460 ec76064_3062_1_339) (Bool.or Bool.false Bool.true) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_618 K ec76064_3062_1_460 ec76064_3062_1_339 Bool.false Bool.true (ec76064_3062_1_1028 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1041 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_257 (ec76064_3062_1_774 K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_257 (ec76064_3062_1_542 m K) (ec76064_3062_1_774 K) (ec76064_3062_1_1027 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1042 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_210 (ec76064_3062_1_713 K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_210 (ec76064_3062_1_383 K) (ec76064_3062_1_713 K) (ec76064_3062_1_1041 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1044 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_383 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_210) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_210 (ec76064_3062_1_383 K) (ec76064_3062_1_713 K) (ec76064_3062_1_1041 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1053 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_149 (ec76064_3062_1_683 K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_149 (ec76064_3062_1_40 K) (ec76064_3062_1_683 K) (ec76064_3062_1_1042 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1066 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_98 ec76064_3062_1_497 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_98 (ec76064_3062_1_379 K) ec76064_3062_1_497 (ec76064_3062_1_1053 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1077 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) ec76064_3062_1_46 ec76064_3062_1_259 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_924 m K ec76064_3062_1_46 ec76064_3062_1_393 ec76064_3062_1_259 (ec76064_3062_1_1066 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1082 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → Not (ec76064_3062_1_53 (ec76064_3062_1_474 K) ec76064_3062_1_123) → False :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (h : Not (ec76064_3062_1_53 (ec76064_3062_1_474 K) ec76064_3062_1_123)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K) (Nat.add ec76064_3062_1_561 ec76064_3062_1_553) (ec76064_3062_1_618 K ec76064_3062_1_561 ec76064_3062_1_553 Bool.true Bool.true (ec76064_3062_1_1029 K hK (ec76064_3062_1_630 K ec76064_3062_1_297 Bool.true (nat_lit 127) (ec76064_3062_1_622 K (ec76064_3062_1_381 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_256 (nat_lit 0) (ec76064_3062_1_611 K ec76064_3062_1_8 (ec76064_3062_1_381 K) ec76064_3062_1_238 (ec76064_3062_1_829 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_3062_1_615 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K) (Nat.add ec76064_3062_1_198 ec76064_3062_1_348) (ec76064_3062_1_381 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_127 ec76064_3062_1_13) (nat_lit 0) (ec76064_3062_1_665 K ec76064_3062_1_13 (ec76064_3062_1_381 K) (ec76064_3062_1_443 K) (ec76064_3062_1_668 K)) (ec76064_3062_1_672 K) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_669 K) ec76064_3062_1_198 ec76064_3062_1_348 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_669 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_404 K) (nat_lit 0) ec76064_3062_1_152 (ec76064_3062_1_672 K) (ec76064_3062_1_665 K (nat_lit 1) (ec76064_3062_1_404 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec76064_3062_1_840 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_495 K) (ec76064_3062_1_404 K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_182 (ec76064_3062_1_495 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_3062_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true ec76064_3062_1_123 (ec76064_3062_1_481 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_3062_1_474 K) ec76064_3062_1_123 h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_3062_1_495 K) (ec76064_3062_1_404 K) (ec76064_3062_1_826 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_3062_1_669 K) (ec76064_3062_1_404 K) (ec76064_3062_1_399 K) ec76064_3062_1_155 ec76064_3062_1_212 (ec76064_3062_1_666 K (nat_lit 1) (ec76064_3062_1_404 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec76064_3062_1_840 K)) (ec76064_3062_1_666 K ec76064_3062_1_13 (ec76064_3062_1_381 K) (ec76064_3062_1_443 K) (ec76064_3062_1_668 K)) (ec76064_3062_1_387 K))))))) (ec76064_3062_1_618 K ec76064_3062_1_316 ec76064_3062_1_457 Bool.true Bool.false (ec76064_3062_1_630 K ec76064_3062_1_232 Bool.true (nat_lit 3399) (ec76064_3062_1_622 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 (nat_lit 0) ec76064_3062_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_615 K)) (ec76064_3062_1_607 K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208)) (ec76064_3062_1_881 K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_3062_1_630 K ec76064_3062_1_440 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_3062_1_615 K) (ec76064_3062_1_100 K) (ec76064_3062_1_381 K) ec76064_3062_1_333 ec76064_3062_1_242 (ec76064_3062_1_628 K (ec76064_3062_1_40 K) ec76064_3062_1_294 (nat_lit 8) (ec76064_3062_1_611 K ec76064_3062_1_114 (ec76064_3062_1_40 K) (ec76064_3062_1_493 K) (ec76064_3062_1_603 K))) (ec76064_3062_1_607 K ec76064_3062_1_8 (ec76064_3062_1_381 K) ec76064_3062_1_238 (ec76064_3062_1_829 K)) (ec76064_3062_1_290 K))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1083 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → ec76064_3062_1_53 (ec76064_3062_1_474 K) ec76064_3062_1_123 :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ @Classical.byContradiction (ec76064_3062_1_53 (ec76064_3062_1_474 K) ec76064_3062_1_123) (ec76064_3062_1_1082 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1093 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (ec76064_3062_1_474 K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_684 m p) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_551 m p) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.concentrated_of_rate I ec_h0 m p (ec76064_3062_1_551 m p) (ec76064_3062_1_684 m p) a b c (ec76064_3062_1_474 K) (ec76064_3062_1_474 K) ha hc (@ec76064_3062_1_482 ec76064_3062_1_123 (ec76064_3062_1_360 K) (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec76064_3062_1_123 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec76064_3062_1_145 ec76064_3062_1_123 (nat_lit 1) ec76064_3062_1_154) (@Eq.refl.{1} Bool (ec76064_3062_1_126 (nat_lit 1)))) (@ec76064_3062_1_125 K ec76064_3062_1_85 ec76064_3062_1_101 (@lt_of_lt_of_le.{0} Real ec76064_3062_1_56 ec76064_3062_1_131 ec76064_3062_1_376 K (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec76064_3062_1_376 (nat_lit 10) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec76064_3062_1_541 (@Eq.refl.{1} Bool (ec76064_3062_1_126 (nat_lit 10)))) hK) ec76064_3062_1_104)) (ec76064_3062_1_1083 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1094 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_684 m p) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_551 m p) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) ↦ ec76064_3062_1_1093 I ec_h0 m p K a b c ha hc hK hgap

omit [Fintype I] in
theorem ec76064_3062_1_1095 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_684 m p) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_551 m p) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1094 I ec_h0 m p K a b c ha hc hK hgap hp

omit [Fintype I] in
theorem ec76064_3062_1_1097 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) ec76064_3062_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224)) (ec76064_3062_1_1077 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1113 :
    ∀ (m : Nat) (K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add (nat_lit 0) ec76064_3062_1_500) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_936 m K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 (nat_lit 0) ec76064_3062_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_921 m K)) (ec76064_3062_1_1097 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1114 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add (nat_lit 0) ec76064_3062_1_500) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1113 m K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_3062_1_1124 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 785)) ec76064_3062_1_510) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_510 Bool.true (nat_lit 785) (ec76064_3062_1_1114 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1244 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_551 m p) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1095 I ec_h0 m p K a b c ha hc hK hgap hp (ec76064_3062_1_1161 m p K hK hm hp)

omit [Fintype I] in
theorem ec76064_3062_1_1245 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1244 I ec_h0 m p K a b c ha hc hK hgap hm hp (ec76064_3062_1_875 m p K hm hp)

omit [Fintype I] in
theorem ec76064_3062_1_1273 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_684 m p) (ec76064_3062_1_551 m p)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1245 I ec_h0 m p K a b c ha hc hK hgap hm hp (@Eq.mpr.{0} (ec76064_3062_1_53 (ec76064_3062_1_787 m p) ec76064_3062_1_123) (ec76064_3062_1_53 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_73 m)) (@id.{0} (@Eq.{1} Prop (ec76064_3062_1_53 (ec76064_3062_1_787 m p) ec76064_3062_1_123) (ec76064_3062_1_53 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_73 m))) (@Mathlib.Tactic.FieldSimp.le_eq_cancel_le.{0} Real ec76064_3062_1_207 Real.partialOrder (@PosMulStrictMono.toPosMulMono.{0} Real ec76064_3062_1_314 Real.partialOrder ec76064_3062_1_85) ec76064_3062_1_506 (ec76064_3062_1_787 m p) ec76064_3062_1_123 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_73 m) (ec76064_3062_1_455 m) (@ec76064_3062_1_358 (ec76064_3062_1_787 m p) (ec76064_3062_1_843 m p) (ec76064_3062_1_716 m) (ec76064_3062_1_455 m) (ec76064_3062_1_426 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@Eq.trans.{1} Real (ec76064_3062_1_787 m p) (ec76064_3062_1_843 m p) (ec76064_3062_1_843 m p) (@ec76064_3062_1_418 (ec76064_3062_1_746 m p) (ec76064_3062_1_814 m p) (ec76064_3062_1_347 m p) (ec76064_3062_1_347 m p) (@Eq.trans.{1} Real (ec76064_3062_1_746 m p) (ec76064_3062_1_814 m p) (ec76064_3062_1_814 m p) (@ec76064_3062_1_418 (ec76064_3062_1_684 m p) (ec76064_3062_1_739 m p) (ec76064_3062_1_398 m) (ec76064_3062_1_464 m) (@Eq.trans.{1} Real (ec76064_3062_1_684 m p) (ec76064_3062_1_739 m p) (ec76064_3062_1_739 m p) (@ec76064_3062_1_66 ec76064_3062_1_351 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_551 m p) (ec76064_3062_1_698 m p) (@rfl.{1} Real (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@Eq.trans.{1} Real (ec76064_3062_1_551 m p) (ec76064_3062_1_698 m p) (ec76064_3062_1_698 m p) (@ec76064_3062_1_418 (ec76064_3062_1_390 m) (ec76064_3062_1_466 m) (ec76064_3062_1_347 m p) (ec76064_3062_1_347 m p) (@Eq.trans.{1} Real (ec76064_3062_1_466 m) (ec76064_3062_1_466 m) (ec76064_3062_1_466 m) (ec76064_3062_1_241 m (fun (x : Real) ↦ ec76064_3062_1_401 x ec76064_3062_1_95) (ec76064_3062_1_124 m)) (@rfl.{1} Real (ec76064_3062_1_466 m))) (ec76064_3062_1_375 m p)) (@rfl.{1} Real (ec76064_3062_1_698 m p)))) (@rfl.{1} Real (ec76064_3062_1_739 m p))) (@Eq.trans.{1} Real (ec76064_3062_1_464 m) (ec76064_3062_1_464 m) (ec76064_3062_1_464 m) (ec76064_3062_1_241 m (fun (x : Real) ↦ ec76064_3062_1_401 x ec76064_3062_1_102) (ec76064_3062_1_124 m)) (@rfl.{1} Real (ec76064_3062_1_464 m)))) (@rfl.{1} Real (ec76064_3062_1_814 m p))) (ec76064_3062_1_375 m p)) (@rfl.{1} Real (ec76064_3062_1_843 m p))) (@Eq.trans.{1} Real (ec76064_3062_1_843 m p) (ec76064_3062_1_696 m p) (ec76064_3062_1_716 m) (@ec76064_3062_1_205 (ec76064_3062_1_679 m p) (ec76064_3062_1_465 m p) (ec76064_3062_1_670 m p) (ec76064_3062_1_814 m p) (ec76064_3062_1_347 m p) (@ec76064_3062_1_205 (ec76064_3062_1_681 m p) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_272 m) ec76064_3062_1_71) (ec76064_3062_1_679 m p) (ec76064_3062_1_739 m p) (ec76064_3062_1_464 m) (@Mathlib.Tactic.FieldSimp.NF.div_eq_eval.{0} Real ec76064_3062_1_137 (ec76064_3062_1_340 m) (ec76064_3062_1_550 m p) (ec76064_3062_1_681 m p) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_698 m p) (@Eq.trans.{1} Real (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_426 m) (@Eq.refl.{1} Real (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (ec76064_3062_1_204 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m))) (@ec76064_3062_1_205 (ec76064_3062_1_362 m) (ec76064_3062_1_465 m p) (ec76064_3062_1_550 m p) (ec76064_3062_1_466 m) (ec76064_3062_1_347 m p) (@ec76064_3062_1_422 m ec76064_3062_1_95 (@of_decide_eq_true (@Ne.{1} Nat ec76064_3062_1_95 ec76064_3062_1_82) ec76064_3062_1_412 (@id.{0} (@Eq.{1} Bool (@Decidable.decide (@Ne.{1} Nat ec76064_3062_1_95 ec76064_3062_1_82) ec76064_3062_1_412) Bool.true) (@Eq.refl.{1} Bool Bool.true))) (ec76064_3062_1_73 m) (ec76064_3062_1_625 m)) (ec76064_3062_1_790 m p) (@Mathlib.Tactic.FieldSimp.NF.mul_eq_eval₃.{0} Real ec76064_3062_1_109 (ec76064_3062_1_273 m) (ec76064_3062_1_416 m p) ec76064_3062_1_71 ec76064_3062_1_71 (ec76064_3062_1_362 m) (ec76064_3062_1_329 (ec76064_3062_1_214 (ec76064_3062_1_362 m))))) (@ec76064_3062_1_356 m (ec76064_3062_1_416 m p) ec76064_3062_1_71 (ec76064_3062_1_362 m) (ec76064_3062_1_479 m) (@ec76064_3062_1_356 m (ec76064_3062_1_273 m) ec76064_3062_1_71 ec76064_3062_1_71 (ec76064_3062_1_340 m) (ec76064_3062_1_300 (ec76064_3062_1_426 m))))) (@ec76064_3062_1_422 m ec76064_3062_1_102 (@of_decide_eq_true (@Ne.{1} Nat ec76064_3062_1_102 ec76064_3062_1_82) ec76064_3062_1_414 (@id.{0} (@Eq.{1} Bool (@Decidable.decide (@Ne.{1} Nat ec76064_3062_1_102 ec76064_3062_1_82) ec76064_3062_1_414) Bool.true) (@Eq.refl.{1} Bool Bool.true))) (ec76064_3062_1_73 m) (ec76064_3062_1_625 m)) (@Mathlib.Tactic.FieldSimp.NF.mul_eq_eval₁.{0} Real ec76064_3062_1_109 (ec76064_3062_1_445 m p) (ec76064_3062_1_272 m) (ec76064_3062_1_479 m) ec76064_3062_1_71 (ec76064_3062_1_477 m) (@ec76064_3062_1_156 ec76064_3062_1_178 ec76064_3062_1_93 (ec76064_3062_1_73 m) (ec76064_3062_1_340 m) ec76064_3062_1_71 (ec76064_3062_1_340 m) (ec76064_3062_1_329 (ec76064_3062_1_426 m))))) (ec76064_3062_1_790 m p) (@ec76064_3062_1_156 ec76064_3062_1_169 ec76064_3062_1_106 (ec76064_3062_1_347 m p) (ec76064_3062_1_477 m) ec76064_3062_1_71 (ec76064_3062_1_477 m) (ec76064_3062_1_329 (ec76064_3062_1_214 (ec76064_3062_1_477 m))))) (@Eq.symm.{1} Real (ec76064_3062_1_716 m) (ec76064_3062_1_696 m p) (@Mathlib.Tactic.FieldSimp.NF.eval_mul_eval_cons_zero.{0} Real ec76064_3062_1_109 (ec76064_3062_1_347 m p) (ec76064_3062_1_392 m) (ec76064_3062_1_340 m) (ec76064_3062_1_477 m) (ec76064_3062_1_340 m) (@Mathlib.Tactic.FieldSimp.NF.eval_cons_mul_eval.{0} Real ec76064_3062_1_109 ec76064_3062_1_169 (ec76064_3062_1_73 m) ec76064_3062_1_71 (ec76064_3062_1_340 m) (ec76064_3062_1_340 m) (@Mathlib.Tactic.FieldSimp.NF.eval_mul_eval_cons.{0} Real ec76064_3062_1_109 ec76064_3062_1_106 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_448)) (@Mathlib.Tactic.FieldSimp.NF.eval_cons_of_pow_eq_zero.{0} Real ec76064_3062_1_109 ec76064_3062_1_90 (@of_decide_eq_true (@Eq.{1} Int ec76064_3062_1_90 ec76064_3062_1_90) ec76064_3062_1_253 (@id.{0} (@Eq.{1} Bool (@Decidable.decide (@Eq.{1} Int ec76064_3062_1_90 ec76064_3062_1_90) ec76064_3062_1_253) Bool.true) (@Eq.refl.{1} Bool Bool.true))) (ec76064_3062_1_347 m p) (@ne_of_gt.{0} Real ec76064_3062_1_56 (ec76064_3062_1_347 m p) ec76064_3062_1_131 (ec76064_3062_1_753 m p hp)) (ec76064_3062_1_340 m))))) (@rfl.{1} Real (ec76064_3062_1_716 m)) (@ec76064_3062_1_295 (ec76064_3062_1_426 m) (ec76064_3062_1_426 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@ec76064_3062_1_282 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_743) (@Eq.mpr.{0} (@Eq.{1} Real (ec76064_3062_1_441 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@Eq.{1} Real (ec76064_3062_1_725 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec76064_3062_1_441 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@Eq.{1} Real (ec76064_3062_1_725 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m))) (@ec76064_3062_1_23 (ec76064_3062_1_441 m) (ec76064_3062_1_725 m) (fun (_a : Real) ↦ @Eq.{1} Real _a (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (ec76064_3062_1_224 (ec76064_3062_1_228 m) ec76064_3062_1_71))) (@Eq.trans.{1} Real (ec76064_3062_1_725 m) (ec76064_3062_1_504 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_361 (ec76064_3062_1_504 m)) (ec76064_3062_1_337 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)))))) (@ec76064_3062_1_358 ec76064_3062_1_123 ec76064_3062_1_378 (ec76064_3062_1_724 m) (ec76064_3062_1_455 m) (ec76064_3062_1_434 m) (ec76064_3062_1_73 m) (@rfl.{1} Real ec76064_3062_1_123) (@Eq.trans.{1} Real ec76064_3062_1_378 ec76064_3062_1_313 (ec76064_3062_1_724 m) (@Mathlib.Tactic.FieldSimp.NF.one_eq_eval.{0} Real ec76064_3062_1_137) (@Eq.symm.{1} Real (ec76064_3062_1_724 m) ec76064_3062_1_313 (@Mathlib.Tactic.FieldSimp.NF.eval_cons_mul_eval_cons_neg.{0} Real ec76064_3062_1_109 ec76064_3062_1_169 (ec76064_3062_1_73 m) (@LT.lt.ne'.{0} Real ec76064_3062_1_56 (ec76064_3062_1_73 m) (@ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real ec76064_3062_1_323)) (ec76064_3062_1_588 m K hm)) ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_448))) (@rfl.{1} Real (ec76064_3062_1_724 m)) (@ec76064_3062_1_295 (ec76064_3062_1_434 m) (ec76064_3062_1_434 m) (ec76064_3062_1_73 m) (@ec76064_3062_1_282 (ec76064_3062_1_73 m) ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_71 ec76064_3062_1_743) (@Eq.mpr.{0} (@Eq.{1} Real (ec76064_3062_1_453 m) (ec76064_3062_1_73 m)) (@Eq.{1} Real (ec76064_3062_1_733 m) (ec76064_3062_1_73 m)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec76064_3062_1_453 m) (ec76064_3062_1_73 m)) (@Eq.{1} Real (ec76064_3062_1_733 m) (ec76064_3062_1_73 m))) (@ec76064_3062_1_23 (ec76064_3062_1_453 m) (ec76064_3062_1_733 m) (fun (_a : Real) ↦ @Eq.{1} Real _a (ec76064_3062_1_73 m)) (ec76064_3062_1_224 (ec76064_3062_1_277 m) ec76064_3062_1_71))) (@Eq.trans.{1} Real (ec76064_3062_1_733 m) (ec76064_3062_1_528 m) (ec76064_3062_1_73 m) (ec76064_3062_1_361 (ec76064_3062_1_528 m)) (ec76064_3062_1_337 (ec76064_3062_1_73 m)))))) (@Mathlib.Tactic.FieldSimp.NF.cons_pos.{0} Real ec76064_3062_1_137 Real.partialOrder ec76064_3062_1_85 (@inferInstance.{0} (@PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_3062_1_343) (@MulZeroClass.toZero.{0} Real ec76064_3062_1_343) ec76064_3062_1_56) (@PosMulReflectLE.toPosMulReflectLT.{0} Real ec76064_3062_1_314 Real.partialOrder ec76064_3062_1_506)) Real.instZeroLEOneClass ec76064_3062_1_169 (ec76064_3062_1_73 m) (ec76064_3062_1_588 m K hm) ec76064_3062_1_71 (@zero_lt_one.{0} Real ec76064_3062_1_323 ec76064_3062_1_336 Real.partialOrder Real.instZeroLEOneClass (@NeZero.one.{0} Real ec76064_3062_1_258 (@GroupWithZero.toNontrivial.{0} Real ec76064_3062_1_137)))))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.odd_upper m))

omit [Fintype I] in
theorem ec76064_3062_1_1274 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LE.le.{0} Real Real.instLE b (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1273 I ec_h0 m p K a b c ha hc hK hgap hm hp (@div_mul_cancel₀.{0} Real ec76064_3062_1_140 (ec76064_3062_1_551 m p) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@LT.lt.ne'.{0} Real Real.instPreorder (ec76064_3062_1_551 m p) ec76064_3062_1_131 (ec76064_3062_1_875 m p K hm hp)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec70422_1120_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_41 :
    Nat :=
  ec70422_1120_1_35 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_47 :
    Nat :=
  ec70422_1120_1_31 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_62 :
    Nat :=
  ec70422_1120_1_53 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_63 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_64 :
    Nat :=
  ec70422_1120_1_52 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_65 :
    Nat :=
  ec70422_1120_1_35 ec70422_1120_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_66 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_67 :
    Nat :=
  ec70422_1120_1_51 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_68 :
    Nat :=
  ec70422_1120_1_58 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_70 :
    Nat :=
  ec70422_1120_1_59 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_73 :
    Nat :=
  Nat.mul (nat_lit 9) ec70422_1120_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_74 :
    Nat :=
  ec70422_1120_1_61 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_79 :
    Nat :=
  ec70422_1120_1_53 ec70422_1120_1_1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_80 :
    Nat :=
  ec70422_1120_1_59 ec70422_1120_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_81 :
    Nat :=
  ec70422_1120_1_50 ec70422_1120_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_82 :
    Nat :=
  ec70422_1120_1_61 ec70422_1120_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_84 :
    Nat :=
  ec70422_1120_1_54 ec70422_1120_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_86 :
    Nat :=
  ec70422_1120_1_52 ec70422_1120_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_90 :
    Nat :=
  ec70422_1120_1_51 ec70422_1120_1_1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_91 :
    Nat :=
  ec70422_1120_1_58 ec70422_1120_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_94 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec70422_1120_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_99 :
    Nat :=
  ec70422_1120_1_59 ec70422_1120_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_100 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_101 :
    Nat :=
  ec70422_1120_1_50 ec70422_1120_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_103 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_86

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_104 :
    Nat :=
  Nat.mul (nat_lit 9) ec70422_1120_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_105 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1120_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_106 :
    Nat :=
  ec70422_1120_1_52 ec70422_1120_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_107 :
    Nat :=
  ec70422_1120_1_54 ec70422_1120_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_108 :
    Nat :=
  ec70422_1120_1_53 ec70422_1120_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_112 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec70422_1120_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_124 :
    Nat :=
  Nat.add ec70422_1120_1_73 ec70422_1120_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_126 :
    Nat :=
  Nat.add ec70422_1120_1_74 ec70422_1120_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_127 :
    Nat :=
  Nat.add ec70422_1120_1_79 ec70422_1120_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_129 :
    Nat :=
  Nat.add ec70422_1120_1_67 ec70422_1120_1_90

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_130 :
    Nat :=
  Nat.add ec70422_1120_1_70 ec70422_1120_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_137 :
    Nat :=
  Nat.add ec70422_1120_1_104 ec70422_1120_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_140 :
    Nat :=
  Nat.add ec70422_1120_1_107 ec70422_1120_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_142 :
    Nat :=
  Nat.add ec70422_1120_1_105 ec70422_1120_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_156 :
    Nat :=
  Nat.add ec70422_1120_1_101 ec70422_1120_1_130

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_158 :
    Nat :=
  Nat.add ec70422_1120_1_126 ec70422_1120_1_106

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_161 :
    Nat :=
  Nat.add ec70422_1120_1_108 ec70422_1120_1_129

omit [Fintype I] in
theorem ec70422_1120_1_163 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) ec70422_1120_1_29 (ec70422_1120_1_147 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)

omit [Fintype I] in
theorem ec70422_1120_1_164 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_29 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)

omit [Fintype I] in
theorem ec70422_1120_1_165 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_29 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)

omit [Fintype I] in
theorem ec70422_1120_1_167 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_162 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_162 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_162 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_162 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_178 :
    Nat :=
  Nat.add ec70422_1120_1_137 ec70422_1120_1_112

omit [Fintype I] in
theorem ec70422_1120_1_196 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)

omit [Fintype I] in
theorem ec70422_1120_1_197 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_39 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)

omit [Fintype I] in
theorem ec70422_1120_1_199 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) ec70422_1120_1_39 (ec70422_1120_1_168 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)

omit [Fintype I] in
theorem ec70422_1120_1_200 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_39 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_203 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_205 :
    Nat :=
  Nat.add ec70422_1120_1_103 ec70422_1120_1_158

omit [Fintype I] in
theorem ec70422_1120_1_209 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)

omit [Fintype I] in
theorem ec70422_1120_1_210 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_49 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)

omit [Fintype I] in
theorem ec70422_1120_1_212 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) ec70422_1120_1_49 (ec70422_1120_1_190 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)

omit [Fintype I] in
theorem ec70422_1120_1_215 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_49 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)

omit [Fintype I] in
theorem ec70422_1120_1_216 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_214 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_214 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_214 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_214 n)

omit [Fintype I] in
theorem ec70422_1120_1_217 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_214 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_214 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_214 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_214 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_219 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_224 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_226 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_235 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_145

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_237 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1120_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_238 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_150

omit [Fintype I] in
theorem ec70422_1120_1_242 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)

omit [Fintype I] in
theorem ec70422_1120_1_243 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)

omit [Fintype I] in
theorem ec70422_1120_1_244 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_40 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)

omit [Fintype I] in
theorem ec70422_1120_1_246 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_40 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)

omit [Fintype I] in
theorem ec70422_1120_1_247 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) ec70422_1120_1_42 (ec70422_1120_1_233 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)

omit [Fintype I] in
theorem ec70422_1120_1_248 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) ec70422_1120_1_40 (ec70422_1120_1_234 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)

omit [Fintype I] in
theorem ec70422_1120_1_250 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_42 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)

omit [Fintype I] in
theorem ec70422_1120_1_251 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_42 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)

omit [Fintype I] in
theorem ec70422_1120_1_252 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_245 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1120_1_245 n)

omit [Fintype I] in
theorem ec70422_1120_1_253 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_245 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_245 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_245 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_245 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_260 :
    Nat :=
  Nat.add ec70422_1120_1_203 ec70422_1120_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_262 :
    Nat :=
  ec70422_1120_1_3 ec70422_1120_1_260

omit [Fintype I] in
theorem ec70422_1120_1_268 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) ec70422_1120_1_0 ec70422_1120_1_85 :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) ec70422_1120_1_0 (ec70422_1120_1_102 n) ec70422_1120_1_85 (ec70422_1120_1_163 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_280 :
    Nat :=
  Nat.add ec70422_1120_1_219 ec70422_1120_1_224

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_286 :
    Nat :=
  ec70422_1120_1_13 ec70422_1120_1_280

omit [Fintype I] in
theorem ec70422_1120_1_288 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) ec70422_1120_1_19 (ec70422_1120_1_148 n) :=
  fun (n : Real) ↦ ec70422_1120_1_196 n ec70422_1120_1_19 n (ec70422_1120_1_148 n) (ec70422_1120_1_199 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_292 :
    Nat :=
  Nat.add ec70422_1120_1_237 ec70422_1120_1_238

omit [Fintype I] in
theorem ec70422_1120_1_296 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) ec70422_1120_1_23 (ec70422_1120_1_146 n) :=
  fun (n : Real) ↦ ec70422_1120_1_209 n ec70422_1120_1_23 ec70422_1120_1_60 (ec70422_1120_1_146 n) (ec70422_1120_1_212 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_301 :
    Nat :=
  Nat.add ec70422_1120_1_292 ec70422_1120_1_226

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_302 :
    Nat :=
  ec70422_1120_1_3 ec70422_1120_1_301

omit [Fintype I] in
theorem ec70422_1120_1_303 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) ec70422_1120_1_4 (ec70422_1120_1_116 n) :=
  fun (n : Real) ↦ ec70422_1120_1_196 n ec70422_1120_1_4 ec70422_1120_1_38 (ec70422_1120_1_116 n) (ec70422_1120_1_288 n)

omit [Fintype I] in
theorem ec70422_1120_1_304 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)) ec70422_1120_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_39 ec70422_1120_1_4) :=
  fun (n : Real) ↦ ec70422_1120_1_200 n ec70422_1120_1_4 ec70422_1120_1_38 (ec70422_1120_1_116 n) (ec70422_1120_1_288 n)

omit [Fintype I] in
theorem ec70422_1120_1_306 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) ec70422_1120_1_24 (ec70422_1120_1_151 n) :=
  fun (n : Real) ↦ ec70422_1120_1_242 n ec70422_1120_1_24 (ec70422_1120_1_139 n) (ec70422_1120_1_151 n) (ec70422_1120_1_248 n)

omit [Fintype I] in
theorem ec70422_1120_1_307 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) ec70422_1120_1_25 (ec70422_1120_1_149 n) :=
  fun (n : Real) ↦ ec70422_1120_1_243 n ec70422_1120_1_25 (ec70422_1120_1_139 n) (ec70422_1120_1_149 n) (ec70422_1120_1_247 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_310 :
    Nat :=
  Nat.add ec70422_1120_1_262 ec70422_1120_1_286

omit [Fintype I] in
theorem ec70422_1120_1_312 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)) ec70422_1120_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_49 ec70422_1120_1_9) :=
  fun (n : Real) ↦ ec70422_1120_1_210 n ec70422_1120_1_9 ec70422_1120_1_38 (ec70422_1120_1_115 n) (ec70422_1120_1_296 n)

omit [Fintype I] in
theorem ec70422_1120_1_313 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) ec70422_1120_1_9 (ec70422_1120_1_115 n) :=
  fun (n : Real) ↦ ec70422_1120_1_209 n ec70422_1120_1_9 ec70422_1120_1_38 (ec70422_1120_1_115 n) (ec70422_1120_1_296 n)

omit [Fintype I] in
theorem ec70422_1120_1_316 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) ec70422_1120_1_6 (ec70422_1120_1_119 n) :=
  fun (n : Real) ↦ ec70422_1120_1_242 n ec70422_1120_1_6 ec70422_1120_1_60 (ec70422_1120_1_119 n) (ec70422_1120_1_306 n)

omit [Fintype I] in
theorem ec70422_1120_1_317 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) ec70422_1120_1_1 (ec70422_1120_1_117 n) :=
  fun (n : Real) ↦ ec70422_1120_1_243 n ec70422_1120_1_1 ec70422_1120_1_60 (ec70422_1120_1_117 n) (ec70422_1120_1_307 n)

omit [Fintype I] in
theorem ec70422_1120_1_322 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)) (ec70422_1120_1_102 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_42 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1120_1_250 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1120_1_317 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_323 :
    Nat :=
  Nat.add ec70422_1120_1_299 ec70422_1120_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_332 :
    Nat :=
  Nat.add ec70422_1120_1_310 ec70422_1120_1_323

omit [Fintype I] in
theorem ec70422_1120_1_334 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)

omit [Fintype I] in
theorem ec70422_1120_1_335 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_153 (ec70422_1120_1_333 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)

omit [Fintype I] in
theorem ec70422_1120_1_336 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)

omit [Fintype I] in
theorem ec70422_1120_1_338 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)

omit [Fintype I] in
theorem ec70422_1120_1_339 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_341 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_342 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_343 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_344 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_345 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_347 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_349 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_123 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 (Nat.add ec70422_1120_1_95 ec70422_1120_1_122) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_123 (nat_lit 0) (ec70422_1120_1_37 ec70422_1120_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1120_1_185) (ec70422_1120_1_183 ec70422_1120_1_9 ec70422_1120_1_123 ec70422_1120_1_87 ec70422_1120_1_181) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1120_1_185 ec70422_1120_1_95 ec70422_1120_1_122 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1120_1_185 ec70422_1120_1_71 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1120_1_185 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 (nat_lit 0) ec70422_1120_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1120_1_185) (ec70422_1120_1_184 (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1120_1_287) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1120_1_185 ec70422_1120_1_56 ec70422_1120_1_123 ec70422_1120_1_72 ec70422_1120_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1120_1_185 ec70422_1120_1_38 ec70422_1120_1_43 (nat_lit 10) (ec70422_1120_1_183 (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1120_1_287)) (ec70422_1120_1_184 ec70422_1120_1_9 ec70422_1120_1_123 ec70422_1120_1_87 ec70422_1120_1_181) ec70422_1120_1_152))

omit [Fintype I] in
theorem ec70422_1120_1_350 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_123 n ec70422_1120_1_349 hn

omit [Fintype I] in
theorem ec70422_1120_1_352 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_150 (ec70422_1120_1_331 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_150 ec70422_1120_1_14 (ec70422_1120_1_331 n) (ec70422_1120_1_335 n)

omit [Fintype I] in
theorem ec70422_1120_1_353 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1120_1_57 (ec70422_1120_1_102 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n) (Nat.add ec70422_1120_1_142 ec70422_1120_1_156) ec70422_1120_1_57 (ec70422_1120_1_102 n) (Nat.mul (nat_lit 9) ec70422_1120_1_80) (ec70422_1120_1_50 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1120_1_198 n) ec70422_1120_1_38 ec70422_1120_1_80 (nat_lit 9) (ec70422_1120_1_304 n)) (ec70422_1120_1_197 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70422_1120_1_303 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_198 n) ec70422_1120_1_142 ec70422_1120_1_156 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1120_1_198 n) ec70422_1120_1_56 n ec70422_1120_1_105 ec70422_1120_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1120_1_198 n) ec70422_1120_1_38 ec70422_1120_1_81 (nat_lit 10) (ec70422_1120_1_197 n ec70422_1120_1_4 ec70422_1120_1_38 (ec70422_1120_1_116 n) (ec70422_1120_1_288 n))) (ec70422_1120_1_200 n ec70422_1120_1_19 n (ec70422_1120_1_148 n) (ec70422_1120_1_199 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70422_1120_1_56 ec70422_1120_1_123 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1120_1_123 ec70422_1120_1_56 ec70422_1120_1_152) hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_198 n) n (ec70422_1120_1_109 n ec70422_1120_1_38) ec70422_1120_1_101 ec70422_1120_1_130 (ec70422_1120_1_197 n ec70422_1120_1_19 n (ec70422_1120_1_148 n) (ec70422_1120_1_199 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1120_1_198 n) (ec70422_1120_1_102 n) ec70422_1120_1_38 ec70422_1120_1_70 ec70422_1120_1_80 (ec70422_1120_1_200 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70422_1120_1_303 n)) (ec70422_1120_1_304 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor n).2))

omit [Fintype I] in
theorem ec70422_1120_1_354 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) ec70422_1120_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_145) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_145 ec70422_1120_1_16 (ec70422_1120_1_330 n) (ec70422_1120_1_352 n)

omit [Fintype I] in
theorem ec70422_1120_1_355 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_145 (ec70422_1120_1_330 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_145 ec70422_1120_1_16 (ec70422_1120_1_330 n) (ec70422_1120_1_352 n)

omit [Fintype I] in
theorem ec70422_1120_1_356 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_144 (ec70422_1120_1_328 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_144 ec70422_1120_1_15 (ec70422_1120_1_328 n) (ec70422_1120_1_355 n)

omit [Fintype I] in
theorem ec70422_1120_1_357 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_141 (ec70422_1120_1_327 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_141 ec70422_1120_1_17 (ec70422_1120_1_327 n) (ec70422_1120_1_356 n)

omit [Fintype I] in
theorem ec70422_1120_1_358 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_135 (ec70422_1120_1_326 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_135 (ec70422_1120_1_97 n) (ec70422_1120_1_326 n) (ec70422_1120_1_357 n)

omit [Fintype I] in
theorem ec70422_1120_1_359 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_128 (ec70422_1120_1_325 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_128 (ec70422_1120_1_110 n) (ec70422_1120_1_325 n) (ec70422_1120_1_358 n)

omit [Fintype I] in
theorem ec70422_1120_1_360 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_120 (ec70422_1120_1_321 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_120 (ec70422_1120_1_192 n) (ec70422_1120_1_321 n) (ec70422_1120_1_359 n)

omit [Fintype I] in
theorem ec70422_1120_1_362 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_114 (ec70422_1120_1_315 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_114 (ec70422_1120_1_227 n) (ec70422_1120_1_315 n) (ec70422_1120_1_360 n)

omit [Fintype I] in
theorem ec70422_1120_1_363 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_227 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_114) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_114 (ec70422_1120_1_227 n) (ec70422_1120_1_315 n) (ec70422_1120_1_360 n)

omit [Fintype I] in
theorem ec70422_1120_1_364 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_227 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_114) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_114 (ec70422_1120_1_227 n) (ec70422_1120_1_315 n) (ec70422_1120_1_360 n)

omit [Fintype I] in
theorem ec70422_1120_1_365 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70422_1120_1_139 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec70422_1120_1_102 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec70422_1120_1_139 n) (ec70422_1120_1_102 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n) (Nat.add ec70422_1120_1_83 ec70422_1120_1_205) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_139 n) (nat_lit 0) (ec70422_1120_1_61 ec70422_1120_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1120_1_245 n)) (ec70422_1120_1_244 n ec70422_1120_1_24 (ec70422_1120_1_139 n) (ec70422_1120_1_151 n) (ec70422_1120_1_248 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1120_1_253 n ec70422_1120_1_83 ec70422_1120_1_205 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1120_1_245 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_102 n) (nat_lit 0) ec70422_1120_1_64 (ec70422_1120_1_252 n) (ec70422_1120_1_246 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1120_1_316 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1120_1_77 n)).1) (ec70422_1120_1_253 n ec70422_1120_1_103 ec70422_1120_1_158 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_245 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_60 (nat_lit 0) ec70422_1120_1_86 (ec70422_1120_1_252 n) (ec70422_1120_1_246 n ec70422_1120_1_6 ec70422_1120_1_60 (ec70422_1120_1_119 n) (ec70422_1120_1_306 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 ec70422_1120_1_60 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1120_1_60 ec70422_1120_1_38 ec70422_1120_1_138))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1120_1_245 n) (ec70422_1120_1_134 n) (ec70422_1120_1_139 n) ec70422_1120_1_126 ec70422_1120_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1120_1_245 n) (ec70422_1120_1_102 n) ec70422_1120_1_60 ec70422_1120_1_74 ec70422_1120_1_82 (ec70422_1120_1_244 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1120_1_316 n)) (ec70422_1120_1_244 n ec70422_1120_1_6 ec70422_1120_1_60 (ec70422_1120_1_119 n) (ec70422_1120_1_306 n))) (ec70422_1120_1_246 n ec70422_1120_1_24 (ec70422_1120_1_139 n) (ec70422_1120_1_151 n) (ec70422_1120_1_248 n)) (ec70422_1120_1_113 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n) (Nat.add ec70422_1120_1_161 ec70422_1120_1_127) (ec70422_1120_1_139 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1120_1_102 n)) (ec70422_1120_1_51 ec70422_1120_1_25) (Nat.mul (nat_lit 2) ec70422_1120_1_62) (ec70422_1120_1_250 n ec70422_1120_1_25 (ec70422_1120_1_139 n) (ec70422_1120_1_149 n) (ec70422_1120_1_247 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1120_1_249 n) (ec70422_1120_1_102 n) ec70422_1120_1_62 (nat_lit 2) (ec70422_1120_1_251 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1120_1_317 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_249 n) ec70422_1120_1_161 ec70422_1120_1_127 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1120_1_249 n) (ec70422_1120_1_139 n) (ec70422_1120_1_134 n) ec70422_1120_1_108 ec70422_1120_1_129 (ec70422_1120_1_251 n ec70422_1120_1_25 (ec70422_1120_1_139 n) (ec70422_1120_1_149 n) (ec70422_1120_1_247 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1120_1_249 n) (ec70422_1120_1_102 n) ec70422_1120_1_60 ec70422_1120_1_67 ec70422_1120_1_90 (ec70422_1120_1_322 n) (ec70422_1120_1_250 n ec70422_1120_1_1 ec70422_1120_1_60 (ec70422_1120_1_117 n) (ec70422_1120_1_307 n))) (ec70422_1120_1_113 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1120_1_249 n) ec70422_1120_1_60 (ec70422_1120_1_102 n) ec70422_1120_1_79 ec70422_1120_1_67 (ec70422_1120_1_251 n ec70422_1120_1_1 ec70422_1120_1_60 (ec70422_1120_1_117 n) (ec70422_1120_1_307 n)) (ec70422_1120_1_322 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n) (Nat.add ec70422_1120_1_140 ec70422_1120_1_178) ec70422_1120_1_60 (ec70422_1120_1_102 n) (ec70422_1120_1_58 ec70422_1120_1_23) (ec70422_1120_1_54 (nat_lit 1)) (ec70422_1120_1_210 n ec70422_1120_1_23 ec70422_1120_1_60 (ec70422_1120_1_146 n) (ec70422_1120_1_212 n)) (ec70422_1120_1_215 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70422_1120_1_313 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70422_1120_1_216 n ec70422_1120_1_140 ec70422_1120_1_178 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1120_1_214 n) ec70422_1120_1_60 ec70422_1120_1_38 ec70422_1120_1_107 ec70422_1120_1_91 (ec70422_1120_1_215 n ec70422_1120_1_23 ec70422_1120_1_60 (ec70422_1120_1_146 n) (ec70422_1120_1_212 n)) (ec70422_1120_1_312 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1120_1_60 ec70422_1120_1_38 ec70422_1120_1_138)) (ec70422_1120_1_216 n ec70422_1120_1_137 ec70422_1120_1_112 Bool.true Bool.true (ec70422_1120_1_217 n ec70422_1120_1_57 (ec70422_1120_1_102 n) ec70422_1120_1_104 ec70422_1120_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1120_1_214 n) ec70422_1120_1_38 ec70422_1120_1_84 (nat_lit 9) (ec70422_1120_1_215 n ec70422_1120_1_9 ec70422_1120_1_38 (ec70422_1120_1_115 n) (ec70422_1120_1_296 n))) (ec70422_1120_1_210 n (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70422_1120_1_313 n)) (ec70422_1120_1_353 n hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1120_1_214 n) ec70422_1120_1_100 Bool.true (nat_lit 7) (ec70422_1120_1_217 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 (nat_lit 0) ec70422_1120_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1120_1_214 n)) (ec70422_1120_1_312 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit [Fintype I] in
theorem ec70422_1120_1_366 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_192 n) ec70422_1120_1_15) ec70422_1120_1_281 → @Eq.{1} Real (ec70422_1120_1_227 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_192 n) ec70422_1120_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_208 ec70422_1120_1_281) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_342 n (ec70422_1120_1_227 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_192 n) ec70422_1120_1_15) ec70422_1120_1_208 ec70422_1120_1_281 (ec70422_1120_1_364 n)

omit [Fintype I] in
theorem ec70422_1120_1_367 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_111 (ec70422_1120_1_309 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_111 (ec70422_1120_1_221 n) (ec70422_1120_1_309 n) (ec70422_1120_1_362 n)

omit [Fintype I] in
theorem ec70422_1120_1_368 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_221 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_111) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_111 (ec70422_1120_1_221 n) (ec70422_1120_1_309 n) (ec70422_1120_1_362 n)

omit [Fintype I] in
theorem ec70422_1120_1_369 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_221 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_111) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_111 (ec70422_1120_1_221 n) (ec70422_1120_1_309 n) (ec70422_1120_1_362 n)

omit [Fintype I] in
theorem ec70422_1120_1_370 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_98 (ec70422_1120_1_300 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_98 ec70422_1120_1_131 (ec70422_1120_1_300 n) (ec70422_1120_1_367 n)

omit [Fintype I] in
theorem ec70422_1120_1_371 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) ec70422_1120_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_98) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_98 ec70422_1120_1_131 (ec70422_1120_1_300 n) (ec70422_1120_1_367 n)

omit [Fintype I] in
theorem ec70422_1120_1_372 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1120_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_98) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_98 ec70422_1120_1_131 (ec70422_1120_1_300 n) (ec70422_1120_1_367 n)

omit [Fintype I] in
theorem ec70422_1120_1_373 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (ec70422_1120_1_227 n) ec70422_1120_1_207 → @Eq.{1} Real (ec70422_1120_1_221 n) (ec70422_1120_1_227 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_206 ec70422_1120_1_207) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_342 n (ec70422_1120_1_221 n) (ec70422_1120_1_227 n) ec70422_1120_1_206 ec70422_1120_1_207 (ec70422_1120_1_369 n)

omit [Fintype I] in
theorem ec70422_1120_1_374 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (ec70422_1120_1_12 n) ec70422_1120_1_179 → @LE.le.{0} Real Real.instLE ec70422_1120_1_131 (ec70422_1120_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_203 ec70422_1120_1_179) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_343 n ec70422_1120_1_131 (ec70422_1120_1_12 n) ec70422_1120_1_203 ec70422_1120_1_179 (ec70422_1120_1_372 n)

omit [Fintype I] in
theorem ec70422_1120_1_375 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_89 (ec70422_1120_1_291 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_89 (ec70422_1120_1_143 n) (ec70422_1120_1_291 n) (ec70422_1120_1_370 n)

omit [Fintype I] in
theorem ec70422_1120_1_376 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_143 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_89) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_89 (ec70422_1120_1_143 n) (ec70422_1120_1_291 n) (ec70422_1120_1_370 n)

omit [Fintype I] in
theorem ec70422_1120_1_377 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_143 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_89) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_89 (ec70422_1120_1_143 n) (ec70422_1120_1_291 n) (ec70422_1120_1_370 n)

omit [Fintype I] in
theorem ec70422_1120_1_378 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1120_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1120_1_36 ec70422_1120_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_292 ec70422_1120_1_226) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_339 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1120_1_36 ec70422_1120_1_14) ec70422_1120_1_17 ec70422_1120_1_292 ec70422_1120_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1120_1_337 n) ec70422_1120_1_36 ec70422_1120_1_14 ec70422_1120_1_237 ec70422_1120_1_238 (ec70422_1120_1_341 n ec70422_1120_1_16 ec70422_1120_1_235 (nat_lit 1) (ec70422_1120_1_336 n ec70422_1120_1_145 ec70422_1120_1_16 (ec70422_1120_1_330 n) (ec70422_1120_1_352 n))) (ec70422_1120_1_336 n ec70422_1120_1_150 ec70422_1120_1_14 (ec70422_1120_1_331 n) (ec70422_1120_1_335 n))) (ec70422_1120_1_338 n ec70422_1120_1_141 ec70422_1120_1_17 (ec70422_1120_1_327 n) (ec70422_1120_1_356 n))

omit [Fintype I] in
theorem ec70422_1120_1_379 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_292 ec70422_1120_1_226) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_378 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit [Fintype I] in
theorem ec70422_1120_1_380 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70422_1120_1_143 n)) (Nat.mul (nat_lit 3) ec70422_1120_1_194) :=
  fun (n : Real) ↦ ec70422_1120_1_345 n (ec70422_1120_1_143 n) ec70422_1120_1_194 (nat_lit 3) (ec70422_1120_1_377 n)

omit [Fintype I] in
theorem ec70422_1120_1_381 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_191 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_76) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_76 (ec70422_1120_1_191 n) (ec70422_1120_1_255 n) (ec70422_1120_1_375 n)

omit [Fintype I] in
theorem ec70422_1120_1_382 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_191 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_76) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_76 (ec70422_1120_1_191 n) (ec70422_1120_1_255 n) (ec70422_1120_1_375 n)

omit [Fintype I] in
theorem ec70422_1120_1_383 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_76 (ec70422_1120_1_255 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_76 (ec70422_1120_1_191 n) (ec70422_1120_1_255 n) (ec70422_1120_1_375 n)

omit [Fintype I] in
theorem ec70422_1120_1_384 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_110 n) ec70422_1120_1_136) ec70422_1120_1_265 → @LE.le.{0} Real Real.instLE (ec70422_1120_1_143 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_110 n) ec70422_1120_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_193 ec70422_1120_1_265) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_343 n (ec70422_1120_1_143 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_110 n) ec70422_1120_1_136) ec70422_1120_1_193 ec70422_1120_1_265 (ec70422_1120_1_376 n)

omit [Fintype I] in
theorem ec70422_1120_1_385 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 1279)) ec70422_1120_1_301) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_301 Bool.false (nat_lit 1279) (ec70422_1120_1_379 n)

omit [Fintype I] in
theorem ec70422_1120_1_386 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_12 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_45) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_45 (ec70422_1120_1_12 n) (ec70422_1120_1_236 n) (ec70422_1120_1_383 n)

omit [Fintype I] in
theorem ec70422_1120_1_387 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_12 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_45) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_45 (ec70422_1120_1_12 n) (ec70422_1120_1_236 n) (ec70422_1120_1_383 n)

omit [Fintype I] in
theorem ec70422_1120_1_388 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_45 (ec70422_1120_1_236 n) :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_45 (ec70422_1120_1_12 n) (ec70422_1120_1_236 n) (ec70422_1120_1_383 n)

omit [Fintype I] in
theorem ec70422_1120_1_389 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_192 n) ec70422_1120_1_15) (Nat.add ec70422_1120_1_211 ec70422_1120_1_229) :=
  fun (n : Real) ↦ ec70422_1120_1_347 n (ec70422_1120_1_192 n) ec70422_1120_1_15 ec70422_1120_1_211 ec70422_1120_1_229 (ec70422_1120_1_338 n ec70422_1120_1_120 (ec70422_1120_1_192 n) (ec70422_1120_1_321 n) (ec70422_1120_1_359 n)) (ec70422_1120_1_338 n ec70422_1120_1_144 ec70422_1120_1_15 (ec70422_1120_1_328 n) (ec70422_1120_1_355 n))

omit [Fintype I] in
theorem ec70422_1120_1_390 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70422_1120_1_143 n)) ec70422_1120_1_202 → @Eq.{1} Real (ec70422_1120_1_191 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70422_1120_1_143 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_189 ec70422_1120_1_202) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_342 n (ec70422_1120_1_191 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70422_1120_1_143 n)) ec70422_1120_1_189 ec70422_1120_1_202 (ec70422_1120_1_382 n)

omit [Fintype I] in
theorem ec70422_1120_1_391 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1120_1_12 n))) (Nat.mul (nat_lit 8) ec70422_1120_1_180) :=
  fun (n : Real) ↦ ec70422_1120_1_341 n (ec70422_1120_1_12 n) ec70422_1120_1_180 (nat_lit 8) (ec70422_1120_1_387 n)

omit [Fintype I] in
theorem ec70422_1120_1_392 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_22 ec70422_1120_1_169 :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_22 (ec70422_1120_1_125 n) ec70422_1120_1_169 (ec70422_1120_1_388 n)

omit [Fintype I] in
theorem ec70422_1120_1_393 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (ec70422_1120_1_125 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_22) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_22 (ec70422_1120_1_125 n) ec70422_1120_1_169 (ec70422_1120_1_388 n)

omit [Fintype I] in
theorem ec70422_1120_1_394 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1120_1_125 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_22) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_22 (ec70422_1120_1_125 n) ec70422_1120_1_169 (ec70422_1120_1_388 n)

omit [Fintype I] in
theorem ec70422_1120_1_396 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1120_1_110 n) (ec70422_1120_1_97 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_219 ec70422_1120_1_224) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_343 n (ec70422_1120_1_110 n) (ec70422_1120_1_97 n) ec70422_1120_1_219 ec70422_1120_1_224 (ec70422_1120_1_336 n ec70422_1120_1_128 (ec70422_1120_1_110 n) (ec70422_1120_1_325 n) (ec70422_1120_1_358 n)) (ec70422_1120_1_338 n ec70422_1120_1_135 (ec70422_1120_1_97 n) (ec70422_1120_1_326 n) (ec70422_1120_1_357 n))

omit [Fintype I] in
theorem ec70422_1120_1_397 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) ec70422_1120_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 ec70422_1120_1_10) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n ec70422_1120_1_10 ec70422_1120_1_132 ec70422_1120_1_92 (ec70422_1120_1_392 n)

omit [Fintype I] in
theorem ec70422_1120_1_398 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) ec70422_1120_1_10 ec70422_1120_1_92 :=
  fun (n : Real) ↦ ec70422_1120_1_334 n ec70422_1120_1_10 ec70422_1120_1_132 ec70422_1120_1_92 (ec70422_1120_1_392 n)

omit [Fintype I] in
theorem ec70422_1120_1_399 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1120_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 ec70422_1120_1_10) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n ec70422_1120_1_10 ec70422_1120_1_132 ec70422_1120_1_92 (ec70422_1120_1_392 n)

omit [Fintype I] in
theorem ec70422_1120_1_400 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (ec70422_1120_1_125 n) ec70422_1120_1_173 → @Eq.{1} Real (ec70422_1120_1_125 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1120_1_12 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_187 ec70422_1120_1_173) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_339 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1120_1_12 n)) (ec70422_1120_1_125 n) ec70422_1120_1_187 ec70422_1120_1_173 (ec70422_1120_1_391 n)

omit [Fintype I] in
theorem ec70422_1120_1_401 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (ec70422_1120_1_221 n) ec70422_1120_1_204 → @LT.lt.{0} Real Real.instLT (ec70422_1120_1_125 n) (ec70422_1120_1_221 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_172 ec70422_1120_1_204) Bool.true :=
  fun (n : Real) ↦ ec70422_1120_1_344 n (ec70422_1120_1_125 n) (ec70422_1120_1_221 n) ec70422_1120_1_172 ec70422_1120_1_204 (ec70422_1120_1_394 n)

omit [Fintype I] in
theorem ec70422_1120_1_402 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) ec70422_1120_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1120_1_338 n (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70864)) (ec70422_1120_1_398 n)

omit [Fintype I] in
theorem ec70422_1120_1_403 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1120_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1120_1_336 n (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70864)) (ec70422_1120_1_398 n)

omit [Fintype I] in
theorem ec70422_1120_1_404 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1120_1_132) (Nat.mul (nat_lit 1) ec70422_1120_1_171) :=
  fun (n : Real) ↦ ec70422_1120_1_345 n ec70422_1120_1_132 ec70422_1120_1_171 (nat_lit 1) (ec70422_1120_1_397 n)

omit [Fintype I] in
theorem ec70422_1120_1_405 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1120_1_132)) (Nat.mul (nat_lit 594) ec70422_1120_1_166) :=
  fun (n : Real) ↦ ec70422_1120_1_341 n ec70422_1120_1_132 ec70422_1120_1_166 (nat_lit 594) (ec70422_1120_1_399 n)

omit [Fintype I] in
theorem ec70422_1120_1_406 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) ec70422_1120_1_16 ec70422_1120_1_232 → @Eq.{1} Real ec70422_1120_1_16 ec70422_1120_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_166 ec70422_1120_1_232) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_339 n ec70422_1120_1_132 ec70422_1120_1_16 ec70422_1120_1_166 ec70422_1120_1_232 (ec70422_1120_1_399 n)

omit [Fintype I] in
theorem ec70422_1120_1_407 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) ec70422_1120_1_132 ec70422_1120_1_171 → @Eq.{1} Real ec70422_1120_1_132 ec70422_1120_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_159 ec70422_1120_1_171) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_339 n ec70422_1120_1_38 ec70422_1120_1_132 ec70422_1120_1_159 ec70422_1120_1_171 (ec70422_1120_1_403 n)

omit [Fintype I] in
theorem ec70422_1120_1_408 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1120_1_14) ec70422_1120_1_241 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1120_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1120_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_175 ec70422_1120_1_241) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_343 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1120_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1120_1_14) ec70422_1120_1_175 ec70422_1120_1_241 (ec70422_1120_1_405 n)

omit [Fintype I] in
theorem ec70422_1120_1_409 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add (nat_lit 0) ec70422_1120_1_160) Bool.true :=
  fun (n : Real) ↦ ec70422_1120_1_344 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 (nat_lit 0) ec70422_1120_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1120_1_337 n)) (ec70422_1120_1_402 n)

omit [Fintype I] in
theorem ec70422_1120_1_410 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add (nat_lit 0) ec70422_1120_1_160) Bool.true :=
  fun (n : Real) ↦ ec70422_1120_1_409 n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1120_1_411 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1120_1_131 ec70422_1120_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_225 ec70422_1120_1_201) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_339 n ec70422_1120_1_17 ec70422_1120_1_131 ec70422_1120_1_225 ec70422_1120_1_201 (ec70422_1120_1_336 n ec70422_1120_1_141 ec70422_1120_1_17 (ec70422_1120_1_327 n) (ec70422_1120_1_356 n)) (ec70422_1120_1_371 n)

omit [Fintype I] in
theorem ec70422_1120_1_412 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_225 ec70422_1120_1_201) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_411 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec70422_1120_1_123 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit [Fintype I] in
theorem ec70422_1120_1_413 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 2969)) ec70422_1120_1_170) Bool.true :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_170 Bool.true (nat_lit 2969) (ec70422_1120_1_410 n)

omit [Fintype I] in
theorem ec70422_1120_1_414 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_219 ec70422_1120_1_224) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_396 n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec70422_1120_1_102 n) (ec70422_1120_1_78 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n) (Nat.add ec70422_1120_1_124 ec70422_1120_1_94) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_102 n) (nat_lit 0) (ec70422_1120_1_31 ec70422_1120_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1120_1_162 n)) (ec70422_1120_1_164 n ec70422_1120_1_0 (ec70422_1120_1_102 n) ec70422_1120_1_85 (ec70422_1120_1_163 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_162 n) ec70422_1120_1_124 ec70422_1120_1_94 Bool.true Bool.true (ec70422_1120_1_167 n ec70422_1120_1_57 (ec70422_1120_1_102 n) ec70422_1120_1_73 ec70422_1120_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1120_1_162 n) ec70422_1120_1_38 ec70422_1120_1_47 (nat_lit 9) (ec70422_1120_1_164 n (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec70422_1120_1_268 n))) (ec70422_1120_1_165 n ec70422_1120_1_0 (ec70422_1120_1_102 n) ec70422_1120_1_85 (ec70422_1120_1_163 n)) (ec70422_1120_1_353 n hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1120_1_162 n) ec70422_1120_1_63 Bool.true (nat_lit 8) (ec70422_1120_1_167 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1120_1_38 (nat_lit 0) ec70422_1120_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1120_1_162 n)) (ec70422_1120_1_165 n (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec70422_1120_1_268 n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

omit [Fintype I] in
theorem ec70422_1120_1_415 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 1279)) ec70422_1120_1_275) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_275 Bool.false (nat_lit 1279) (ec70422_1120_1_412 n)

omit [Fintype I] in
theorem ec70422_1120_1_416 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 767)) ec70422_1120_1_280) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_340 n ec70422_1120_1_280 Bool.false (nat_lit 767) (ec70422_1120_1_414 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_417 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1120_1_16 ec70422_1120_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_166 ec70422_1120_1_232) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_406 n (ec70422_1120_1_354 n)

omit [Fintype I] in
theorem ec70422_1120_1_418 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_166 ec70422_1120_1_232) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_417 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec70422_1120_1_419 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1120_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1120_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_175 ec70422_1120_1_241) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_408 n (ec70422_1120_1_345 n ec70422_1120_1_14 ec70422_1120_1_239 (nat_lit 256) (ec70422_1120_1_338 n ec70422_1120_1_150 ec70422_1120_1_14 (ec70422_1120_1_331 n) (ec70422_1120_1_335 n)))

omit [Fintype I] in
theorem ec70422_1120_1_420 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_175 ec70422_1120_1_241) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_419 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec70422_1120_1_421 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 767)) ec70422_1120_1_270) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_270 Bool.false (nat_lit 767) (ec70422_1120_1_418 n)

omit [Fintype I] in
theorem ec70422_1120_1_422 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 4)) ec70422_1120_1_276) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_276 Bool.false (nat_lit 4) (ec70422_1120_1_420 n)

omit [Fintype I] in
theorem ec70422_1120_1_423 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_273 ec70422_1120_1_279) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_273 ec70422_1120_1_279 Bool.false Bool.false (ec70422_1120_1_421 n)

omit [Fintype I] in
theorem ec70422_1120_1_424 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_97 n) (ec70422_1120_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_222 ec70422_1120_1_179) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_342 n (ec70422_1120_1_97 n) (ec70422_1120_1_12 n) ec70422_1120_1_222 ec70422_1120_1_179 (ec70422_1120_1_336 n ec70422_1120_1_135 (ec70422_1120_1_97 n) (ec70422_1120_1_326 n) (ec70422_1120_1_357 n)) (ec70422_1120_1_386 n)

omit [Fintype I] in
theorem ec70422_1120_1_425 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_221 n) (ec70422_1120_1_227 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_206 ec70422_1120_1_207) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_373 n (ec70422_1120_1_363 n)

omit [Fintype I] in
theorem ec70422_1120_1_426 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_206 ec70422_1120_1_207) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_425 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70422_1120_1_218 n) (ec70422_1120_1_223 n) (ec70422_1120_1_195 n))

omit [Fintype I] in
theorem ec70422_1120_1_427 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1120_1_271) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_271 Bool.false (nat_lit 255) (ec70422_1120_1_426 n)

omit [Fintype I] in
theorem ec70422_1120_1_428 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_222 ec70422_1120_1_179) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_424 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70422_1120_1_78 n) n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules n ec70422_1120_1_30).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec70422_1120_1_350 n hn))))

omit [Fintype I] in
theorem ec70422_1120_1_429 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_192 n) (ec70422_1120_1_191 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_213 ec70422_1120_1_188) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_342 n (ec70422_1120_1_192 n) (ec70422_1120_1_191 n) ec70422_1120_1_213 ec70422_1120_1_188 (ec70422_1120_1_336 n ec70422_1120_1_120 (ec70422_1120_1_192 n) (ec70422_1120_1_321 n) (ec70422_1120_1_359 n)) (ec70422_1120_1_381 n)

omit [Fintype I] in
theorem ec70422_1120_1_430 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_213 ec70422_1120_1_188) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_429 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70422_1120_1_182 n) (ec70422_1120_1_186 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec70422_1120_1_133 n) ec70422_1120_1_27))

omit [Fintype I] in
theorem ec70422_1120_1_431 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_274 ec70422_1120_1_269) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_274 ec70422_1120_1_269 Bool.false Bool.false (ec70422_1120_1_427 n)

omit [Fintype I] in
theorem ec70422_1120_1_432 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 767)) ec70422_1120_1_267) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_340 n ec70422_1120_1_267 Bool.false (nat_lit 767) (ec70422_1120_1_428 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_433 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1120_1_266) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_266 Bool.false (nat_lit 255) (ec70422_1120_1_430 n)

omit [Fintype I] in
theorem ec70422_1120_1_434 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_177 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_272 ec70422_1120_1_177) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_272 ec70422_1120_1_177 Bool.false Bool.true (ec70422_1120_1_432 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_435 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1120_1_337 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_110 n) ec70422_1120_1_136) (Nat.add ec70422_1120_1_220 ec70422_1120_1_176) :=
  fun (n : Real) ↦ ec70422_1120_1_347 n (ec70422_1120_1_110 n) ec70422_1120_1_136 ec70422_1120_1_220 ec70422_1120_1_176 (ec70422_1120_1_338 n ec70422_1120_1_128 (ec70422_1120_1_110 n) (ec70422_1120_1_325 n) (ec70422_1120_1_358 n)) (ec70422_1120_1_404 n)

omit [Fintype I] in
theorem ec70422_1120_1_437 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_227 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_192 n) ec70422_1120_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_208 ec70422_1120_1_281) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_366 n (ec70422_1120_1_389 n)

omit [Fintype I] in
theorem ec70422_1120_1_439 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (ec70422_1120_1_125 n) (ec70422_1120_1_221 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_172 ec70422_1120_1_204) Bool.true :=
  fun (n : Real) ↦ ec70422_1120_1_401 n (ec70422_1120_1_368 n)

omit [Fintype I] in
theorem ec70422_1120_1_440 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec70422_1120_1_131 (ec70422_1120_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_203 ec70422_1120_1_179) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_374 n (ec70422_1120_1_386 n)

omit [Fintype I] in
theorem ec70422_1120_1_441 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_191 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70422_1120_1_143 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_189 ec70422_1120_1_202) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_390 n (ec70422_1120_1_380 n)

omit [Fintype I] in
theorem ec70422_1120_1_442 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_189 ec70422_1120_1_202) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_441 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec70422_1120_1_139 n) ec70422_1120_1_27 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit [Fintype I] in
theorem ec70422_1120_1_443 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_203 ec70422_1120_1_179) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_440 n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70422_1120_1_123 n hn ec70422_1120_1_349)

omit [Fintype I] in
theorem ec70422_1120_1_444 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1120_1_261) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_261 Bool.false (nat_lit 255) (ec70422_1120_1_442 n)

omit [Fintype I] in
theorem ec70422_1120_1_445 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 1279)) ec70422_1120_1_260) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_340 n ec70422_1120_1_260 Bool.false (nat_lit 1279) (ec70422_1120_1_443 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_446 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_278 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_264 ec70422_1120_1_278) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_264 ec70422_1120_1_278 Bool.false Bool.false (ec70422_1120_1_444 n)

omit [Fintype I] in
theorem ec70422_1120_1_447 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_262 ec70422_1120_1_286) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_262 ec70422_1120_1_286 Bool.false Bool.false (ec70422_1120_1_445 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_448 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1120_1_125 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1120_1_12 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_187 ec70422_1120_1_173) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_400 n (ec70422_1120_1_393 n)

omit [Fintype I] in
theorem ec70422_1120_1_449 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_187 ec70422_1120_1_173) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_448 n (ec70422_1120_1_93 n).2.1

omit [Fintype I] in
theorem ec70422_1120_1_450 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1120_1_257) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_257 Bool.false (nat_lit 255) (ec70422_1120_1_449 n)

omit [Fintype I] in
theorem ec70422_1120_1_451 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1120_1_132 ec70422_1120_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_159 ec70422_1120_1_171) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_407 n (ec70422_1120_1_397 n)

omit [Fintype I] in
theorem ec70422_1120_1_452 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_159 ec70422_1120_1_171) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_451 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1120_1_132 ec70422_1120_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

omit [Fintype I] in
theorem ec70422_1120_1_453 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 2969)) ec70422_1120_1_254) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_254 Bool.false (nat_lit 2969) (ec70422_1120_1_452 n)

omit [Fintype I] in
theorem ec70422_1120_1_454 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_256 ec70422_1120_1_258) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_256 ec70422_1120_1_258 Bool.false Bool.false (ec70422_1120_1_453 n)

omit [Fintype I] in
theorem ec70422_1120_1_455 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1120_1_143 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_110 n) ec70422_1120_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_193 ec70422_1120_1_265) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_384 n (ec70422_1120_1_435 n)

omit [Fintype I] in
theorem ec70422_1120_1_456 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_273 ec70422_1120_1_279) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_423 n (ec70422_1120_1_422 n)

omit [Fintype I] in
theorem ec70422_1120_1_457 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_272 ec70422_1120_1_177) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_434 n hn (ec70422_1120_1_413 n)

omit [Fintype I] in
theorem ec70422_1120_1_458 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_294 ec70422_1120_1_297) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_294 ec70422_1120_1_297 Bool.true Bool.false (ec70422_1120_1_457 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_459 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_274 ec70422_1120_1_269) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_431 n (ec70422_1120_1_433 n)

omit [Fintype I] in
theorem ec70422_1120_1_460 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_264 ec70422_1120_1_278) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_446 n (ec70422_1120_1_415 n)

omit [Fintype I] in
theorem ec70422_1120_1_461 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_308 ec70422_1120_1_305) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_308 ec70422_1120_1_305 Bool.false Bool.false (ec70422_1120_1_459 n)

omit [Fintype I] in
theorem ec70422_1120_1_462 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_262 ec70422_1120_1_286) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_447 n hn (ec70422_1120_1_416 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_463 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_193 ec70422_1120_1_265) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_455 n (ec70422_1120_1_365 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_464 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 767)) ec70422_1120_1_293) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_340 n ec70422_1120_1_293 Bool.false (nat_lit 767) (ec70422_1120_1_463 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_465 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_310 ec70422_1120_1_323) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_310 ec70422_1120_1_323 Bool.false Bool.true (ec70422_1120_1_462 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_466 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_256 ec70422_1120_1_258) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_454 n (ec70422_1120_1_450 n)

omit [Fintype I] in
theorem ec70422_1120_1_469 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_308 ec70422_1120_1_305) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_461 n (ec70422_1120_1_460 n)

omit [Fintype I] in
theorem ec70422_1120_1_470 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_294 ec70422_1120_1_297) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_458 n hn (ec70422_1120_1_466 n)

omit [Fintype I] in
theorem ec70422_1120_1_471 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_318 ec70422_1120_1_324) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_318 ec70422_1120_1_324 Bool.true Bool.false (ec70422_1120_1_470 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_472 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_318 ec70422_1120_1_324) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_471 n hn (ec70422_1120_1_469 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_7 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_14 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_39 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_52 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_39 I A u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_53 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_5092_1_299 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_5092_1_238

omit g in
@[reducible] noncomputable def ec48127_5092_1_304 :
    Nat :=
  Nat.mul (nat_lit 594) ec48127_5092_1_266

omit g in
@[reducible] noncomputable def ec48127_5092_1_407 :
    Nat :=
  Nat.add ec48127_5092_1_254 ec48127_5092_1_296

omit g in
@[reducible] noncomputable def ec48127_5092_1_410 :
    Nat :=
  Nat.add ec48127_5092_1_252 ec48127_5092_1_299

omit g in
@[reducible] noncomputable def ec48127_5092_1_420 :
    Nat :=
  Nat.add ec48127_5092_1_338 ec48127_5092_1_260

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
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

@[reducible] noncomputable def ec74239_1292_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_56

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


