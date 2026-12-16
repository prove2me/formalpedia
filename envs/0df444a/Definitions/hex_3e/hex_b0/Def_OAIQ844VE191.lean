-- Prove2me | Definitions.hex_3e.hex_b0.Def_OAIQ844VE191
-- name    : OAIQ844VE191
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:13:40.34473+00:00
-- url     : https://prove2.me/theorems/3eb039c5-1f69-5fc9-8fd6-55b4519f2263
-- title:
--   Definitions bundle OAIQ844VE191 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 301 declarations of OpenAI's Lean: 140 definitions, 1 inductive type or structure and 160 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_245`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_253`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_274`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_282` and 101 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE171`, `OAIQ844VE172`, `OAIQ844VE173`, `OAIQ844VE174` and `OAIQ844VE175` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE208`, `OAIQ844VE209` and `OAIQ844VE210`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8d.hex_c9.Def_OAIQ844VE171
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_92.hex_91.Def_OAIQ844VE174
import Definitions.hex_64.hex_e6.Def_OAIQ844VE175

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec70422_1298_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_103

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_103

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_160 :
    Nat :=
  ec70422_1298_1_143 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_177 :
    Nat :=
  ec70422_1298_1_131 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_189 :
    Nat :=
  ec70422_1298_1_146 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_192 :
    Nat :=
  ec70422_1298_1_154 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_193 :
    Nat :=
  ec70422_1298_1_157 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_199 :
    Nat :=
  ec70422_1298_1_138 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_200 :
    Nat :=
  ec70422_1298_1_158 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_204 :
    Nat :=
  ec70422_1298_1_139 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_215 :
    Nat :=
  ec70422_1298_1_140 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_216 :
    Nat :=
  ec70422_1298_1_159 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_197

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_197

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_235 :
    Nat :=
  ec70422_1298_1_229 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_236 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_240 :
    Nat :=
  ec70422_1298_1_138 ec70422_1298_1_12

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_245 :
    Nat :=
  ec70422_1298_1_140 ec70422_1298_1_12

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_248 :
    Nat :=
  ec70422_1298_1_139 ec70422_1298_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_250 :
    Nat :=
  ec70422_1298_1_143 ec70422_1298_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_251 :
    Nat :=
  ec70422_1298_1_157 ec70422_1298_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_253 :
    Nat :=
  ec70422_1298_1_146 ec70422_1298_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_258 :
    Nat :=
  ec70422_1298_1_131 ec70422_1298_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_262 :
    Nat :=
  Nat.mul (nat_lit 9) ec70422_1298_1_189

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_265 :
    Nat :=
  ec70422_1298_1_154 ec70422_1298_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_270 :
    Nat :=
  ec70422_1298_1_224 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_274 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1298_1_215

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_278 :
    Nat :=
  Nat.mul (nat_lit 36) ec70422_1298_1_200

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_280 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1298_1_193

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_282 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1298_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_283 :
    Nat :=
  ec70422_1298_1_226 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_289 :
    Nat :=
  ec70422_1298_1_225 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_290 :
    Nat :=
  ec70422_1298_1_159 ec70422_1298_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_307 :
    Nat :=
  ec70422_1298_1_131 ec70422_1298_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_310 :
    Nat :=
  ec70422_1298_1_226 ec70422_1298_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_312 :
    Nat :=
  ec70422_1298_1_224 ec70422_1298_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_313 :
    Nat :=
  ec70422_1298_1_138 ec70422_1298_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_317 :
    Nat :=
  ec70422_1298_1_154 ec70422_1298_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_321 :
    Nat :=
  ec70422_1298_1_225 ec70422_1298_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_324 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70422_1298_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_328 :
    Nat :=
  ec70422_1298_1_159 ec70422_1298_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_329 :
    Nat :=
  Nat.mul (nat_lit 4) ec70422_1298_1_253

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_331 :
    Nat :=
  ec70422_1298_1_229 ec70422_1298_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_332 :
    Nat :=
  ec70422_1298_1_158 ec70422_1298_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_333 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1298_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_334 :
    Nat :=
  ec70422_1298_1_157 ec70422_1298_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_335 :
    Nat :=
  Nat.mul (nat_lit 7) ec70422_1298_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_337 :
    Nat :=
  ec70422_1298_1_140 ec70422_1298_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_338 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_339 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1298_1_283

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_340 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_341 :
    Nat :=
  ec70422_1298_1_143 ec70422_1298_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_344 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1298_1_251

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_345 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34)) ec70422_1298_1_236

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_350 :
    Nat :=
  ec70422_1298_1_225 ec70422_1298_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_351 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1298_1_328

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_353 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1298_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_354 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1298_1_307

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_355 :
    Nat :=
  Nat.add ec70422_1298_1_310 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_356 :
    Nat :=
  ec70422_1298_1_224 ec70422_1298_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_357 :
    Nat :=
  ec70422_1298_1_226 ec70422_1298_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_358 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1298_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_364 :
    Nat :=
  ec70422_1298_1_229 ec70422_1298_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_366 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_367 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81)) ec70422_1298_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_378 :
    Nat :=
  ec70422_1298_1_229 ec70422_1298_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_379 :
    Nat :=
  Nat.mul (nat_lit 26) ec70422_1298_1_364

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_380 :
    Nat :=
  ec70422_1298_1_225 ec70422_1298_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_382 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1298_1_357

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_383 :
    Nat :=
  ec70422_1298_1_224 ec70422_1298_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec70422_1298_1_355

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_391 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1298_1_378

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_395 :
    Nat :=
  Nat.mul (nat_lit 12800) ec70422_1298_1_383

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_420 :
    Nat :=
  Nat.add ec70422_1298_1_332 ec70422_1298_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_422 :
    Nat :=
  Nat.add ec70422_1298_1_262 ec70422_1298_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_427 :
    Nat :=
  Nat.add ec70422_1298_1_278 ec70422_1298_1_248

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_441 :
    Nat :=
  Nat.add ec70422_1298_1_337 ec70422_1298_1_240

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_444 :
    Nat :=
  Nat.add ec70422_1298_1_280 ec70422_1298_1_338

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_454 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec70422_1298_1_422

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_455 :
    Nat :=
  Nat.add ec70422_1298_1_351 ec70422_1298_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_456 :
    Nat :=
  Nat.add ec70422_1298_1_329 ec70422_1298_1_341

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_467 :
    Nat :=
  Nat.add ec70422_1298_1_274 ec70422_1298_1_366

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_468 :
    Nat :=
  Nat.add ec70422_1298_1_282 ec70422_1298_1_358

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_475 :
    Nat :=
  ec70422_1298_1_6 ec70422_1298_1_441

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_476 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec70422_1298_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_481 :
    Nat :=
  Nat.add ec70422_1298_1_344 ec70422_1298_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_485 :
    Nat :=
  Nat.add ec70422_1298_1_333 ec70422_1298_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_487 :
    Nat :=
  ec70422_1298_1_2 ec70422_1298_1_468

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_488 :
    Nat :=
  ec70422_1298_1_16 ec70422_1298_1_455

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_492 :
    Nat :=
  Nat.add ec70422_1298_1_382 ec70422_1298_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_499 :
    Nat :=
  ec70422_1298_1_9 ec70422_1298_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_500 :
    Nat :=
  ec70422_1298_1_6 ec70422_1298_1_481

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_503 :
    Nat :=
  Nat.add ec70422_1298_1_324 ec70422_1298_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_504 :
    Nat :=
  Nat.add ec70422_1298_1_353 ec70422_1298_1_380

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_506 :
    Nat :=
  Nat.add ec70422_1298_1_339 ec70422_1298_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_507 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1663)) ec70422_1298_1_492

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_523 :
    Nat :=
  ec70422_1298_1_6 ec70422_1298_1_503

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_527 :
    Nat :=
  ec70422_1298_1_13 ec70422_1298_1_506

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_544 :
    Nat :=
  Nat.add ec70422_1298_1_427 ec70422_1298_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_625 :
    Nat :=
  Nat.add ec70422_1298_1_504 ec70422_1298_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec70422_1298_1_625

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_643 :
    Nat :=
  Nat.add ec70422_1298_1_386 ec70422_1298_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_648 :
    Nat :=
  Nat.add ec70422_1298_1_527 ec70422_1298_1_376

omit [Fintype I] in
theorem ec70422_1298_1_657 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 ec70422_1298_1_207 ec70422_1298_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576

omit [Fintype I] in
theorem ec70422_1298_1_660 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) ec70422_1298_1_116 (ec70422_1298_1_602 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)

omit [Fintype I] in
theorem ec70422_1298_1_661 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)

omit [Fintype I] in
theorem ec70422_1298_1_665 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576

omit [Fintype I] in
theorem ec70422_1298_1_666 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_116 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)

omit [Fintype I] in
theorem ec70422_1298_1_670 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_116 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)

omit [Fintype I] in
theorem ec70422_1298_1_676 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576

omit [Fintype I] in
theorem ec70422_1298_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576

omit [Fintype I] in
theorem ec70422_1298_1_680 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_95 d) :=
  fun (n : Real) ↦ ec70422_1298_1_214 (ec70422_1298_1_616 n)

omit [Fintype I] in
theorem ec70422_1298_1_681 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_669

omit [Fintype I] in
theorem ec70422_1298_1_682 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_95 d) :=
  fun (n : Real) ↦ ec70422_1298_1_172 (ec70422_1298_1_616 n)

omit [Fintype I] in
theorem ec70422_1298_1_683 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_669

omit [Fintype I] in
theorem ec70422_1298_1_685 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_671 n)

omit [Fintype I] in
theorem ec70422_1298_1_686 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_669

omit [Fintype I] in
theorem ec70422_1298_1_688 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_669 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_669

omit [Fintype I] in
theorem ec70422_1298_1_689 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_669

omit [Fintype I] in
theorem ec70422_1298_1_690 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_671 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_671 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_671 n)

omit [Fintype I] in
theorem ec70422_1298_1_692 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_671 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_671 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_671 n)

omit [Fintype I] in
theorem ec70422_1298_1_695 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_693 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_693 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_693 n)

omit [Fintype I] in
theorem ec70422_1298_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_95 d) :=
  ec70422_1298_1_172 ec70422_1298_1_619

omit [Fintype I] in
theorem ec70422_1298_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 ec70422_1298_1_102 ec70422_1298_1_622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622

omit [Fintype I] in
theorem ec70422_1298_1_698 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617

omit [Fintype I] in
theorem ec70422_1298_1_702 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 d t :=
  ec70422_1298_1_165 ec70422_1298_1_619

omit [Fintype I] in
theorem ec70422_1298_1_703 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_95 d) :=
  ec70422_1298_1_214 ec70422_1298_1_619

omit [Fintype I] in
theorem ec70422_1298_1_708 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622

omit [Fintype I] in
theorem ec70422_1298_1_709 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617

omit [Fintype I] in
theorem ec70422_1298_1_711 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_693 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_693 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_693 n)

omit [Fintype I] in
theorem ec70422_1298_1_712 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622

omit [Fintype I] in
theorem ec70422_1298_1_716 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617

omit [Fintype I] in
theorem ec70422_1298_1_717 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622

omit [Fintype I] in
theorem ec70422_1298_1_718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 ec70422_1298_1_103 ec70422_1298_1_617 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617

omit [Fintype I] in
theorem ec70422_1298_1_720 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_694 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_694

omit [Fintype I] in
theorem ec70422_1298_1_722 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_700 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_700 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_700

omit [Fintype I] in
theorem ec70422_1298_1_724 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_700 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_700

omit [Fintype I] in
theorem ec70422_1298_1_727 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_700

omit [Fintype I] in
theorem ec70422_1298_1_728 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_694

omit [Fintype I] in
theorem ec70422_1298_1_729 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_707

omit [Fintype I] in
theorem ec70422_1298_1_730 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_707 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_707

omit [Fintype I] in
theorem ec70422_1298_1_756 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_98 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)

omit [Fintype I] in
theorem ec70422_1298_1_757 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_98 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)

omit [Fintype I] in
theorem ec70422_1298_1_762 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) ec70422_1298_1_98 (ec70422_1298_1_691 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)

omit [Fintype I] in
theorem ec70422_1298_1_764 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)

omit [Fintype I] in
theorem ec70422_1298_1_768 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_761 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_761 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_761 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_761 n)

omit [Fintype I] in
theorem ec70422_1298_1_769 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_761 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_761 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_761 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_761 n)

omit [Fintype I] in
theorem ec70422_1298_1_795 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_69) ec70422_1298_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70422_1298_1_69)) (Nat.mul n ec70422_1298_1_289) :=
  ec70422_1298_1_681 ec70422_1298_1_69 ec70422_1298_1_289

omit [Fintype I] in
theorem ec70422_1298_1_796 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) ec70422_1298_1_113 (ec70422_1298_1_755 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)

omit [Fintype I] in
theorem ec70422_1298_1_798 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)

omit [Fintype I] in
theorem ec70422_1298_1_802 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_113 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)

omit [Fintype I] in
theorem ec70422_1298_1_804 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_113 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)

omit [Fintype I] in
theorem ec70422_1298_1_805 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_800 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_800 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_800 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_829 :
    Nat :=
  Nat.add ec70422_1298_1_523 ec70422_1298_1_641

omit [Fintype I] in
theorem ec70422_1298_1_832 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) ec70422_1298_1_197 (ec70422_1298_1_813 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)

omit [Fintype I] in
theorem ec70422_1298_1_833 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_197 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)

omit [Fintype I] in
theorem ec70422_1298_1_835 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)

omit [Fintype I] in
theorem ec70422_1298_1_836 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_197 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)

omit [Fintype I] in
theorem ec70422_1298_1_837 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_834 n)

omit [Fintype I] in
theorem ec70422_1298_1_838 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_834 n)

omit [Fintype I] in
theorem ec70422_1298_1_839 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_834 n)

omit [Fintype I] in
theorem ec70422_1298_1_840 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_834 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_834 n)

omit [Fintype I] in
theorem ec70422_1298_1_841 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_834 n)

omit [Fintype I] in
theorem ec70422_1298_1_842 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) ec70422_1298_1_108 (ec70422_1298_1_824 n) :=
  fun (n : Real) ↦ ec70422_1298_1_222 (ec70422_1298_1_824 n)

omit [Fintype I] in
theorem ec70422_1298_1_843 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) ec70422_1298_1_110 (ec70422_1298_1_827 n) :=
  fun (n : Real) ↦ ec70422_1298_1_162 (ec70422_1298_1_827 n)

omit [Fintype I] in
theorem ec70422_1298_1_844 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) d t :=
  fun (n : Real) ↦ ec70422_1298_1_188 (ec70422_1298_1_827 n)

omit [Fintype I] in
theorem ec70422_1298_1_845 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_108 d) :=
  fun (n : Real) ↦ ec70422_1298_1_168 (ec70422_1298_1_824 n)

omit [Fintype I] in
theorem ec70422_1298_1_846 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_110 d) :=
  fun (n : Real) ↦ ec70422_1298_1_211 (ec70422_1298_1_827 n)

omit [Fintype I] in
theorem ec70422_1298_1_849 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110 d) :=
  fun (n : Real) ↦ ec70422_1298_1_179 (ec70422_1298_1_827 n)

omit [Fintype I] in
theorem ec70422_1298_1_851 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_108 d) :=
  fun (n : Real) ↦ ec70422_1298_1_201 (ec70422_1298_1_824 n)

omit [Fintype I] in
theorem ec70422_1298_1_854 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_847 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_847 n)

omit [Fintype I] in
theorem ec70422_1298_1_855 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_847 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_847 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_847 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_847 n)

omit [Fintype I] in
theorem ec70422_1298_1_930 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 ec70422_1298_1_105 ec70422_1298_1_490 :=
  ec70422_1298_1_676 ec70422_1298_1_105 ec70422_1298_1_36 ec70422_1298_1_490 ec70422_1298_1_657

omit [Fintype I] in
theorem ec70422_1298_1_931 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) ec70422_1298_1_45 (ec70422_1298_1_524 n) :=
  fun (n : Real) ↦ ec70422_1298_1_661 n ec70422_1298_1_45 (ec70422_1298_1_4 n) (ec70422_1298_1_524 n) (ec70422_1298_1_660 n)

omit [Fintype I] in
theorem ec70422_1298_1_935 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 ec70422_1298_1_44 ec70422_1298_1_400 :=
  ec70422_1298_1_708 ec70422_1298_1_44 ec70422_1298_1_408 ec70422_1298_1_400 ec70422_1298_1_697

omit [Fintype I] in
theorem ec70422_1298_1_936 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 ec70422_1298_1_64 ec70422_1298_1_531 :=
  ec70422_1298_1_702 ec70422_1298_1_64 ec70422_1298_1_34 ec70422_1298_1_531 ec70422_1298_1_710

omit [Fintype I] in
theorem ec70422_1298_1_937 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 ec70422_1298_1_47 ec70422_1298_1_535 :=
  ec70422_1298_1_698 ec70422_1298_1_47 ec70422_1298_1_36 ec70422_1298_1_535 ec70422_1298_1_718

omit [Fintype I] in
theorem ec70422_1298_1_953 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) ec70422_1298_1_54 (ec70422_1298_1_554 n) :=
  fun (n : Real) ↦ ec70422_1298_1_764 n ec70422_1298_1_54 ec70422_1298_1_152 (ec70422_1298_1_554 n) (ec70422_1298_1_762 n)

omit [Fintype I] in
theorem ec70422_1298_1_961 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) ec70422_1298_1_49 (ec70422_1298_1_480 n) :=
  fun (n : Real) ↦ ec70422_1298_1_798 n ec70422_1298_1_49 (ec70422_1298_1_477 n) (ec70422_1298_1_480 n) (ec70422_1298_1_796 n)

omit [Fintype I] in
theorem ec70422_1298_1_973 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 ec70422_1298_1_12 ec70422_1298_1_244 :=
  ec70422_1298_1_708 ec70422_1298_1_12 ec70422_1298_1_37 ec70422_1298_1_244 ec70422_1298_1_935

omit [Fintype I] in
theorem ec70422_1298_1_974 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 ec70422_1298_1_51 ec70422_1298_1_401 :=
  ec70422_1298_1_676 ec70422_1298_1_51 ec70422_1298_1_34 ec70422_1298_1_401 ec70422_1298_1_930

omit [Fintype I] in
theorem ec70422_1298_1_976 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) ec70422_1298_1_19 ec70422_1298_1_263 :=
  fun (n : Real) ↦ ec70422_1298_1_661 n ec70422_1298_1_19 (ec70422_1298_1_402 n) ec70422_1298_1_263 (ec70422_1298_1_931 n)

omit [Fintype I] in
theorem ec70422_1298_1_980 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 ec70422_1298_1_22 ec70422_1298_1_281 :=
  ec70422_1298_1_698 ec70422_1298_1_22 ec70422_1298_1_408 ec70422_1298_1_281 ec70422_1298_1_937

omit [Fintype I] in
theorem ec70422_1298_1_981 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 ec70422_1298_1_28 ec70422_1298_1_269 :=
  ec70422_1298_1_702 ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 ec70422_1298_1_936

omit [Fintype I] in
theorem ec70422_1298_1_985 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) ec70422_1298_1_115 ec70422_1298_1_640 :=
  fun (n : Real) ↦ ec70422_1298_1_835 n ec70422_1298_1_115 (ec70422_1298_1_402 n) ec70422_1298_1_640 (ec70422_1298_1_832 n)

omit [Fintype I] in
theorem ec70422_1298_1_987 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) ec70422_1298_1_43 (ec70422_1298_1_781 n) :=
  fun (n : Real) ↦ ec70422_1298_1_844 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_781 n) (ec70422_1298_1_843 n)

omit [Fintype I] in
theorem ec70422_1298_1_993 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) ec70422_1298_1_10 ec70422_1298_1_252 :=
  fun (n : Real) ↦ ec70422_1298_1_764 n ec70422_1298_1_10 (ec70422_1298_1_450 n) ec70422_1298_1_252 (ec70422_1298_1_953 n)

omit [Fintype I] in
theorem ec70422_1298_1_996 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) ec70422_1298_1_11 ec70422_1298_1_272 :=
  fun (n : Real) ↦ ec70422_1298_1_798 n ec70422_1298_1_11 (ec70422_1298_1_323 n) ec70422_1298_1_272 (ec70422_1298_1_961 n)

omit [Fintype I] in
theorem ec70422_1298_1_997 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 ec70422_1298_1_15 ec70422_1298_1_268 :=
  ec70422_1298_1_676 ec70422_1298_1_15 ec70422_1298_1_37 ec70422_1298_1_268 ec70422_1298_1_974

omit [Fintype I] in
theorem ec70422_1298_1_1006 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_98 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_757 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 152)) (ec70422_1298_1_993 n)

omit [Fintype I] in
theorem ec70422_1298_1_1008 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_207 (nat_lit 1)) :=
  ec70422_1298_1_665 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1298_1_997

omit [Fintype I] in
theorem ec70422_1298_1_1011 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) ec70422_1298_1_39 ec70422_1298_1_437 :=
  fun (n : Real) ↦ ec70422_1298_1_835 n ec70422_1298_1_39 ec70422_1298_1_408 ec70422_1298_1_437 (ec70422_1298_1_985 n)

omit [Fintype I] in
theorem ec70422_1298_1_1018 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n) ec70422_1298_1_7 (ec70422_1298_1_558 n) :=
  fun (n : Real) ↦ ec70422_1298_1_844 n ec70422_1298_1_7 (ec70422_1298_1_450 n) (ec70422_1298_1_558 n) (ec70422_1298_1_987 n)

omit [Fintype I] in
theorem ec70422_1298_1_1019 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_827 n)) (ec70422_1298_1_450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110 ec70422_1298_1_7) :=
  fun (n : Real) ↦ ec70422_1298_1_849 n ec70422_1298_1_7 (ec70422_1298_1_450 n) (ec70422_1298_1_558 n) (ec70422_1298_1_987 n)

omit [Fintype I] in
theorem ec70422_1298_1_1027 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) ec70422_1298_1_5 ec70422_1298_1_234 :=
  fun (n : Real) ↦ ec70422_1298_1_835 n ec70422_1298_1_5 ec70422_1298_1_125 ec70422_1298_1_234 (ec70422_1298_1_1011 n)

omit [Fintype I] in
theorem ec70422_1298_1_1033 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_197 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_833 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) (ec70422_1298_1_1027 n)

omit [Fintype I] in
theorem ec70422_1298_1_1080 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_707 ec70422_1298_1_472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_707 (Nat.add ec70422_1298_1_457 ec70422_1298_1_472) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_707 ec70422_1298_1_457 ec70422_1298_1_472 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_707 ec70422_1298_1_126 ec70422_1298_1_77 ec70422_1298_1_233 ec70422_1298_1_360 (ec70422_1298_1_729 ec70422_1298_1_69 ec70422_1298_1_218 (nat_lit 1173) (ec70422_1298_1_696 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1298_1_981)) (ec70422_1298_1_730 ec70422_1298_1_34 ec70422_1298_1_314 (nat_lit 512) (ec70422_1298_1_703 ec70422_1298_1_64 ec70422_1298_1_34 ec70422_1298_1_531 ec70422_1298_1_710)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576 (Nat.add ec70422_1298_1_499 ec70422_1298_1_829) ec70422_1298_1_126 ec70422_1298_1_77 (Nat.mul (nat_lit 1173) ec70422_1298_1_270) (Nat.mul (nat_lit 512) ec70422_1298_1_350) (ec70422_1298_1_689 ec70422_1298_1_69 ec70422_1298_1_270 (nat_lit 1173) (ec70422_1298_1_677 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1298_1_997)) (ec70422_1298_1_681 ec70422_1298_1_34 ec70422_1298_1_350 (nat_lit 512) (ec70422_1298_1_665 ec70422_1298_1_51 ec70422_1298_1_34 ec70422_1298_1_401 ec70422_1298_1_930)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_688 ec70422_1298_1_499 ec70422_1298_1_829 Bool.true Bool.true (ec70422_1298_1_683 ec70422_1298_1_485 Bool.true (nat_lit 12799) (ec70422_1298_1_686 ec70422_1298_1_156 ec70422_1298_1_76 ec70422_1298_1_333 ec70422_1298_1_367 (ec70422_1298_1_795 (nat_lit 69) ec70422_1298_1_1008) (ec70422_1298_1_689 ec70422_1298_1_37 ec70422_1298_1_312 (nat_lit 100) (ec70422_1298_1_677 ec70422_1298_1_15 ec70422_1298_1_37 ec70422_1298_1_268 ec70422_1298_1_974)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622 (Nat.add ec70422_1298_1_467 ec70422_1298_1_475) ec70422_1298_1_156 ec70422_1298_1_76 (Nat.mul (nat_lit 69) ec70422_1298_1_199) (Nat.mul (nat_lit 100) ec70422_1298_1_245) (ec70422_1298_1_720 ec70422_1298_1_69 ec70422_1298_1_199 (nat_lit 69) (ec70422_1298_1_712 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1298_1_973)) (ec70422_1298_1_728 ec70422_1298_1_37 ec70422_1298_1_245 (nat_lit 100) (ec70422_1298_1_717 ec70422_1298_1_12 ec70422_1298_1_37 ec70422_1298_1_244 ec70422_1298_1_935)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_694 ec70422_1298_1_467 ec70422_1298_1_475 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_694 ec70422_1298_1_156 ec70422_1298_1_423 ec70422_1298_1_274 ec70422_1298_1_366 (ec70422_1298_1_728 ec70422_1298_1_69 ec70422_1298_1_215 (nat_lit 69) (ec70422_1298_1_717 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1298_1_973)) (ec70422_1298_1_720 ec70422_1298_1_408 ec70422_1298_1_313 (nat_lit 100) (ec70422_1298_1_712 ec70422_1298_1_44 ec70422_1298_1_408 ec70422_1298_1_400 ec70422_1298_1_697)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_694 ec70422_1298_1_441 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1298_1_694 ec70422_1298_1_408 ec70422_1298_1_37 ec70422_1298_1_337 ec70422_1298_1_240 (ec70422_1298_1_717 ec70422_1298_1_44 ec70422_1298_1_408 ec70422_1298_1_400 ec70422_1298_1_697) (ec70422_1298_1_712 ec70422_1298_1_12 ec70422_1298_1_37 ec70422_1298_1_244 ec70422_1298_1_935) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec70422_1298_1_688 ec70422_1298_1_523 ec70422_1298_1_641 Bool.true Bool.false (ec70422_1298_1_683 ec70422_1298_1_503 Bool.true (nat_lit 99) (ec70422_1298_1_686 ec70422_1298_1_142 ec70422_1298_1_89 ec70422_1298_1_324 ec70422_1298_1_395 (ec70422_1298_1_795 (nat_lit 20493) ec70422_1298_1_1008) (ec70422_1298_1_689 ec70422_1298_1_36 ec70422_1298_1_383 (nat_lit 12800) (ec70422_1298_1_677 ec70422_1298_1_105 ec70422_1298_1_36 ec70422_1298_1_490 ec70422_1298_1_657)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617 (Nat.add ec70422_1298_1_476 ec70422_1298_1_500) ec70422_1298_1_142 ec70422_1298_1_89 (Nat.mul (nat_lit 20493) ec70422_1298_1_177) (Nat.mul (nat_lit 12800) ec70422_1298_1_334) (ec70422_1298_1_724 ec70422_1298_1_69 ec70422_1298_1_177 (nat_lit 20493) (ec70422_1298_1_716 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1298_1_980)) (ec70422_1298_1_727 ec70422_1298_1_36 ec70422_1298_1_334 (nat_lit 12800) (ec70422_1298_1_709 ec70422_1298_1_47 ec70422_1298_1_36 ec70422_1298_1_535 ec70422_1298_1_718)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_700 ec70422_1298_1_476 ec70422_1298_1_500 Bool.true Bool.false (ec70422_1298_1_722 ec70422_1298_1_444 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_700 ec70422_1298_1_156 ec70422_1298_1_423 ec70422_1298_1_280 ec70422_1298_1_338 (ec70422_1298_1_727 ec70422_1298_1_69 ec70422_1298_1_193 (nat_lit 69) (ec70422_1298_1_709 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1298_1_980)) (ec70422_1298_1_724 ec70422_1298_1_408 ec70422_1298_1_258 (nat_lit 100) (ec70422_1298_1_716 ec70422_1298_1_22 ec70422_1298_1_408 ec70422_1298_1_281 ec70422_1298_1_937)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec70422_1298_1_722 ec70422_1298_1_481 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1298_1_700 ec70422_1298_1_424 ec70422_1298_1_79 ec70422_1298_1_344 ec70422_1298_1_354 (ec70422_1298_1_727 ec70422_1298_1_408 ec70422_1298_1_251 (nat_lit 594) (ec70422_1298_1_709 ec70422_1298_1_22 ec70422_1298_1_408 ec70422_1298_1_281 ec70422_1298_1_937)) (ec70422_1298_1_724 ec70422_1298_1_36 ec70422_1298_1_307 (nat_lit 256) (ec70422_1298_1_716 ec70422_1298_1_47 ec70422_1298_1_36 ec70422_1298_1_535 ec70422_1298_1_718)) ec70422_1298_1_305)))))) (ec70422_1298_1_683 ec70422_1298_1_625 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1298_1_669 ec70422_1298_1_247 ec70422_1298_1_34 ec70422_1298_1_504 ec70422_1298_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70422_1298_1_669 ec70422_1298_1_83 ec70422_1298_1_36 ec70422_1298_1_353 ec70422_1298_1_380 (ec70422_1298_1_681 ec70422_1298_1_37 ec70422_1298_1_321 (nat_lit 1) (ec70422_1298_1_665 ec70422_1298_1_15 ec70422_1298_1_37 ec70422_1298_1_268 ec70422_1298_1_974)) (ec70422_1298_1_665 ec70422_1298_1_105 ec70422_1298_1_36 ec70422_1298_1_490 ec70422_1298_1_657)) (ec70422_1298_1_677 ec70422_1298_1_51 ec70422_1298_1_34 ec70422_1298_1_401 ec70422_1298_1_930) ec70422_1298_1_303))))))

omit [Fintype I] in
theorem ec70422_1298_1_1112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_707 (Nat.add ec70422_1298_1_457 ec70422_1298_1_472) (Bool.or Bool.true Bool.false) :=
  ec70422_1298_1_1107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_707 ec70422_1298_1_443 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1298_1_707 ec70422_1298_1_34 ec70422_1298_1_411 ec70422_1298_1_309 ec70422_1298_1_237 (ec70422_1298_1_696 ec70422_1298_1_64 ec70422_1298_1_34 ec70422_1298_1_531 ec70422_1298_1_710) (ec70422_1298_1_703 ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 ec70422_1298_1_936) ec70422_1298_1_452))

omit [Fintype I] in
theorem ec70422_1298_1_1122 :
    @LT.lt.{0} Real Real.instLT ec70422_1298_1_126 ec70422_1298_1_434 :=
  ec70422_1298_1_176 ec70422_1298_1_619 (Nat.add ec70422_1298_1_457 ec70422_1298_1_472) ec70422_1298_1_126 ec70422_1298_1_434 ec70422_1298_1_254 (Nat.mul (nat_lit 512) ec70422_1298_1_287) (ec70422_1298_1_730 ec70422_1298_1_69 ec70422_1298_1_161 (nat_lit 1173) (ec70422_1298_1_703 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1298_1_981)) (ec70422_1298_1_729 ec70422_1298_1_411 ec70422_1298_1_287 (nat_lit 512) (ec70422_1298_1_696 ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 ec70422_1298_1_936)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec70422_1298_1_1112

omit [Fintype I] in
theorem ec70422_1298_1_1130 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_693 n) (Nat.add ec70422_1298_1_233 ec70422_1298_1_330) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_693 n) ec70422_1298_1_126 ec70422_1298_1_434 ec70422_1298_1_233 ec70422_1298_1_330 (ec70422_1298_1_695 n ec70422_1298_1_69 ec70422_1298_1_218 (nat_lit 1173) (ec70422_1298_1_682 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1298_1_977 n))) (ec70422_1298_1_711 n ec70422_1298_1_411 ec70422_1298_1_237 (nat_lit 512) (ec70422_1298_1_680 n ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 (ec70422_1298_1_933 n))) ec70422_1298_1_1122

omit [Fintype I] in
theorem ec70422_1298_1_1134 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_693 n) ec70422_1298_1_474 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_693 n) (Nat.add ec70422_1298_1_438 ec70422_1298_1_474) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_693 n) ec70422_1298_1_438 ec70422_1298_1_474 Bool.true Bool.false (ec70422_1298_1_1130 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_114

omit [Fintype I] in
theorem ec70422_1646_1_152 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70422_1646_1_114

omit [Fintype I] in
theorem ec70422_1646_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70422_1646_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_183 :
    Nat :=
  ec70422_1646_1_139 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70422_1646_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_193 :
    Nat :=
  ec70422_1646_1_148 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_197 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_114), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 s ec70422_1646_1_114 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70422_1646_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_203 :
    Nat :=
  ec70422_1646_1_148 ec70422_1646_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_219 :
    Nat :=
  ec70422_1646_1_139 ec70422_1646_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_284 :
    Nat :=
  ec70422_1646_1_148 ec70422_1646_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_293 :
    Nat :=
  ec70422_1646_1_139 ec70422_1646_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_294 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_219

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_302 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_304 :
    Nat → Nat :=
  Nat.add ec70422_1646_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_312 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_322 :
    Nat → Nat :=
  Nat.add ec70422_1646_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_417 :
    Nat :=
  Nat.add ec70422_1646_1_293 ec70422_1646_1_219

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_442 :
    Nat :=
  Nat.add ec70422_1646_1_294 ec70422_1646_1_293

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_541 :
    Nat :=
  Nat.add ec70422_1646_1_417 ec70422_1646_1_193

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_568 :
    Nat :=
  Nat.add ec70422_1646_1_442 ec70422_1646_1_193

omit [Fintype I] in
theorem ec70422_1646_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 ec70422_1646_1_114 ec70422_1646_1_466 :=
  ec70422_1646_1_197 ec70422_1646_1_466

omit [Fintype I] in
theorem ec70422_1646_1_595 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 d t :=
  ec70422_1646_1_159 ec70422_1646_1_466

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_702 :
    Nat :=
  ec70422_1646_1_304 ec70422_1646_1_541

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_736 :
    Nat :=
  ec70422_1646_1_322 ec70422_1646_1_568

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

section

open scoped Classical in
/-- Target prepared for the discrepancy. -/
structure Target (B K : ℝ) where
  L : ℕ
  hL : L ≤ K * B
  z : Vars' S → ℤ
  good : label S L z
  old : z ∘ seed S = S.z₀
  small : ∀ i, |(z i : ℝ)| ≤ exp (B * H)
  base : (z none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z none ^ L * z (seed S S.d)) : ℝ)| = exp (T * H)
  short : ∀ i j, sizes H z (v S i j) ≤ T - 1 / B
  det : (mat S z).det ≠ 0

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1611 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_51 ec27162_4222_1_307 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_51 ec27162_4222_1_475 ec27162_4222_1_307 (ec27162_4222_1_1608 A D κ H c S)

omit g in
theorem ec27162_4222_1_1618 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_521 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1418 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762865477119900)) (ec27162_4222_1_1611 A D κ H c S)

omit g in
theorem ec27162_4222_1_1623 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102) (Nat.mul (nat_lit 1048576) ec27162_4222_1_557) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1448 A D κ H c S (nat_lit 1048576) (ec27162_4222_1_1618 A D κ H c S)

omit g in
theorem ec27162_4222_1_1626 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_435 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_435 A)).2.1 (ec27162_4222_1_1625 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1641 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_4222_1_102)) (Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_526) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1488 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_526 (nat_lit 18446744073709551616) (ec27162_4222_1_1479 A D κ H c B S ec27162_4222_1_43 ec27162_4222_1_102 (ec27162_4222_1_821 A D κ H c S) (ec27162_4222_1_1629 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1643 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_773 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_476 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1479 A D κ H c B S (nat_lit 1) (ec27162_4222_1_773 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328800)) (ec27162_4222_1_1634 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1666 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (ec27162_4222_1_11 A) ec27162_4222_1_605 → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_553 ec27162_4222_1_605) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1484 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_11 A) ec27162_4222_1_553 ec27162_4222_1_605 (ec27162_4222_1_1641 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1667 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S))) (Nat.mul (nat_lit 4) ec27162_4222_1_497) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1488 A D κ H c B S (ec27162_4222_1_773 A D κ H c S) ec27162_4222_1_497 (nat_lit 4) (ec27162_4222_1_1643 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1672 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_409 A) (ec27162_4222_1_227 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_858 ec27162_4222_1_1049) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_4222_1_1425 A D κ H c S) (ec27162_4222_1_409 A) (ec27162_4222_1_227 A) ec27162_4222_1_858 ec27162_4222_1_1049 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_499 (ec27162_4222_1_409 A) (ec27162_4222_1_1398 A D κ H c S) (ec27162_4222_1_1421 A D κ H c S)) (ec27162_4222_1_1442 A D κ H c S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102 ec27162_4222_1_831 ec27162_4222_1_557 (ec27162_4222_1_1561 A D κ H c S) (ec27162_4222_1_1618 A D κ H c S))

omit g in
theorem ec27162_4222_1_1674 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_858 ec27162_4222_1_1049) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1672 A D κ H c S (ec27162_4222_1_246 A)

omit g in
theorem ec27162_4222_1_1687 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1222) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1222 Bool.false (nat_lit 24) (ec27162_4222_1_1674 A D κ H c S)

omit g in
theorem ec27162_4222_1_1698 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1318 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1226 ec27162_4222_1_1318) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1226 ec27162_4222_1_1318 Bool.false Bool.true (ec27162_4222_1_1687 A D κ H c S)

omit g in
theorem ec27162_4222_1_1700 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_444 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_711 ec27162_4222_1_593) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1442 A D κ H c S (ec27162_4222_1_444 A D κ H c S) ec27162_4222_1_170 ec27162_4222_1_711 ec27162_4222_1_593 (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_358 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1255 A D κ H c S) (ec27162_4222_1_1590 A D κ H c S)) (ec27162_4222_1_1623 A D κ H c S)

omit g in
theorem ec27162_4222_1_1735 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_435 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_622 ec27162_4222_1_593) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1442 A D κ H c S (ec27162_4222_1_435 A) ec27162_4222_1_170 ec27162_4222_1_622 ec27162_4222_1_593 (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_90 (ec27162_4222_1_435 A) ec27162_4222_1_677 (ec27162_4222_1_1606 A D κ H c S)) (ec27162_4222_1_1623 A D κ H c S)

omit g in
theorem ec27162_4222_1_1756 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_733 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_640 ec27162_4222_1_1082) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1432 A D κ H c S (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_733 A D κ H c S) ec27162_4222_1_640 ec27162_4222_1_1082 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_160 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_965 A) (ec27162_4222_1_1602 A D κ H c S)) (ec27162_4222_1_1442 A D κ H c S (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_446 A) ec27162_4222_1_680 ec27162_4222_1_758 (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_323 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1225 A D κ H c S) (ec27162_4222_1_1594 A D κ H c S)) (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_403 (ec27162_4222_1_446 A) (ec27162_4222_1_1303 A D κ H c S) (ec27162_4222_1_1586 A D κ H c S)))

omit g in
theorem ec27162_4222_1_1768 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_451 A) (ec27162_4222_1_515 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_641 ec27162_4222_1_1079) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1429 A D κ H c S (ec27162_4222_1_451 A) (ec27162_4222_1_515 A) ec27162_4222_1_641 ec27162_4222_1_1079 (ec27162_4222_1_1428 A D κ H c S (ec27162_4222_1_435 A) ec27162_4222_1_626 (nat_lit 65536) (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_90 (ec27162_4222_1_435 A) ec27162_4222_1_677 (ec27162_4222_1_1606 A D κ H c S))) (ec27162_4222_1_1442 A D κ H c S (ec27162_4222_1_409 A) ec27162_4222_1_170 ec27162_4222_1_861 ec27162_4222_1_593 (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_499 (ec27162_4222_1_409 A) (ec27162_4222_1_1398 A D κ H c S) (ec27162_4222_1_1421 A D κ H c S)) (ec27162_4222_1_1623 A D κ H c S))

omit g in
theorem ec27162_4222_1_1795 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_553 ec27162_4222_1_605) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1666 A D κ H c B S (ec27162_4222_1_1619 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1800 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_480) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_480 (ec27162_4222_1_11 A) (ec27162_4222_1_1455 A D κ H c B S) (ec27162_4222_1_1765 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1804 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_486 A D κ H c S) (ec27162_4222_1_555 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_717 ec27162_4222_1_1014) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1429 A D κ H c S (ec27162_4222_1_486 A D κ H c S) (ec27162_4222_1_555 A D κ H c S) ec27162_4222_1_717 ec27162_4222_1_1014 (ec27162_4222_1_1428 A D κ H c S (ec27162_4222_1_466 A D κ H c S) ec27162_4222_1_693 (nat_lit 65536) (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_323 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1225 A D κ H c S) (ec27162_4222_1_1594 A D κ H c S))) (ec27162_4222_1_1700 A D κ H c S)

omit g in
theorem ec27162_4222_1_1807 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_717 ec27162_4222_1_1014) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1804 A D κ H c S (ec27162_4222_1_696 A D κ H c S)

omit g in
theorem ec27162_4222_1_1815 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1170) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1170 Bool.true (nat_lit 1638399) (ec27162_4222_1_1807 A D κ H c S)

omit g in
theorem ec27162_4222_1_1821 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_471 A) (ec27162_4222_1_538 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_775 ec27162_4222_1_966) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1429 A D κ H c S (ec27162_4222_1_471 A) (ec27162_4222_1_538 A) ec27162_4222_1_775 ec27162_4222_1_966 (ec27162_4222_1_1428 A D κ H c S (ec27162_4222_1_446 A) ec27162_4222_1_751 (nat_lit 65536) (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_403 (ec27162_4222_1_446 A) (ec27162_4222_1_1303 A D κ H c S) (ec27162_4222_1_1586 A D κ H c S))) (ec27162_4222_1_1735 A D κ H c S)

omit g in
theorem ec27162_4222_1_1824 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328800) ec27162_4222_1_476 (Nat.add (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec27162_4222_1_497) ec27162_4222_1_605)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S)) ec27162_4222_1_605 (Nat.mul (nat_lit 4) ec27162_4222_1_497) (ec27162_4222_1_1619 A D κ H c B S) (ec27162_4222_1_1667 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1825 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328800) ec27162_4222_1_476 (Nat.add (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (Nat.mul (nat_lit 4) ec27162_4222_1_497) ec27162_4222_1_605)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1824 A D κ H c B S (nat_lit 49)

omit g in
theorem ec27162_4222_1_1826 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1825 A D κ H c B S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_1827 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (Nat.add ec27162_4222_1_1383 ec27162_4222_1_1450) Bool.true → @LE.le.{0} Real Real.instLE (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_773 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1826 A D κ H c B S Bool.true

omit g in
theorem ec27162_4222_1_1839 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_641 ec27162_4222_1_1079) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1768 A D κ H c S (ec27162_4222_1_1589 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1843 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1184) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1184 Bool.true (nat_lit 24) (ec27162_4222_1_1839 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1849 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1198 ec27162_4222_1_1162) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1198 ec27162_4222_1_1162 Bool.true Bool.true (ec27162_4222_1_1843 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1878 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_553 ec27162_4222_1_605) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1795 A D κ H c B S (ec27162_4222_1_1615 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1881 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1121 ec27162_4222_1_1181) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1121 ec27162_4222_1_1181 Bool.false Bool.true (ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1115 Bool.false (nat_lit 107374182399) (ec27162_4222_1_1434 A D κ H c S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_77 A) ec27162_4222_1_826 ec27162_4222_1_777 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_473 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1385 A D κ H c S) (ec27162_4222_1_1524 A D κ H c S)) (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_424 (ec27162_4222_1_77 A) (ec27162_4222_1_1330 A D κ H c S) (ec27162_4222_1_1579 A D κ H c S)) (ec27162_4222_1_53 A))) (ec27162_4222_1_1815 A D κ H c S)

omit g in
theorem ec27162_4222_1_1884 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_4222_1_941) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1481 A D κ H c B S ec27162_4222_1_941 Bool.true (nat_lit 49) (ec27162_4222_1_1878 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1889 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_809 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_270) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_270 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1107 A D κ H c B S) (ec27162_4222_1_1877 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1890 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_270 (ec27162_4222_1_1107 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_270 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1107 A D κ H c B S) (ec27162_4222_1_1877 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1894 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_775 ec27162_4222_1_966) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1821 A D κ H c S (ec27162_4222_1_1626 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1900 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1152) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1152 Bool.true (nat_lit 1638399) (ec27162_4222_1_1894 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1907 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_249 (ec27162_4222_1_1039 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_249 A (ec27162_4222_1_1039 A D κ H c B S) (ec27162_4222_1_1890 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1908 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_809 A D κ H c S))) (Nat.mul (nat_lit 4) ec27162_4222_1_830) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1544 A D κ H c B S (ec27162_4222_1_809 A D κ H c S) ec27162_4222_1_830 (nat_lit 4) (ec27162_4222_1_1889 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1915 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_123 (ec27162_4222_1_828 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_123 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_828 B) (ec27162_4222_1_1907 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1919 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) B ec27162_4222_1_868 → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_835 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_855 ec27162_4222_1_868) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S (ec27162_4222_1_835 A D κ H c S) B ec27162_4222_1_855 ec27162_4222_1_868 (ec27162_4222_1_1908 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1933 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_82 (ec27162_4222_1_448 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_82 ec27162_4222_1_475 (ec27162_4222_1_448 B) (ec27162_4222_1_1915 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1943 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_46 ec27162_4222_1_311 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_46 (ec27162_4222_1_30 B) ec27162_4222_1_311 (ec27162_4222_1_1933 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1950 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31691265003861060642072639897600)) (ec27162_4222_1_1943 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1970 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_4222_1_102)) (Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_694) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1544 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_694 (nat_lit 18446744073709551616) (ec27162_4222_1_1950 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1979 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_11 A) ec27162_4222_1_930 → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_725 ec27162_4222_1_930) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_11 A) ec27162_4222_1_725 ec27162_4222_1_930 (ec27162_4222_1_1970 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1989 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1226 ec27162_4222_1_1318) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1698 A D κ H c S (ec27162_4222_1_1881 A D κ H c S)

omit g in
theorem ec27162_4222_1_1999 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1452 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1399 ec27162_4222_1_1452) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1399 ec27162_4222_1_1452 Bool.true Bool.true (ec27162_4222_1_1989 A D κ H c S)

omit g in
theorem ec27162_4222_1_2023 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_640 ec27162_4222_1_1082) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1756 A D κ H c S (ec27162_4222_1_1911 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2029 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec27162_4222_1_1190) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1190 Bool.false (nat_lit 107374182399) (ec27162_4222_1_2023 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2030 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1200 ec27162_4222_1_1183) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1200 ec27162_4222_1_1183 Bool.false Bool.false (ec27162_4222_1_2029 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2046 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1198 ec27162_4222_1_1162) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1849 A D κ H c B K S g (ec27162_4222_1_1900 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2048 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1333 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1329 ec27162_4222_1_1333) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1329 ec27162_4222_1_1333 Bool.true Bool.false (ec27162_4222_1_2046 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2064 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_835 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_855 ec27162_4222_1_868) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1919 A D κ H c B S (ec27162_4222_1_1866 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2075 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_725 ec27162_4222_1_930) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1979 A D κ H c B S (ec27162_4222_1_1800 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2091 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_725 ec27162_4222_1_930) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2075 A D κ H c B S (ec27162_4222_1_1615 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_2093 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 429496729574)) ec27162_4222_1_1130) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1130 Bool.true (nat_lit 429496729574) (ec27162_4222_1_2091 A D κ H c B K S g)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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

@[reducible] noncomputable def ec74239_1292_1_80 :
    Nat :=
  ec74239_1292_1_73 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_97 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_5

@[reducible] noncomputable def ec74239_1292_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1292_1_97

@[reducible] noncomputable def ec74239_1292_1_115 :
    Nat :=
  ec74239_1292_1_73 ec74239_1292_1_56

@[reducible] noncomputable def ec74239_1292_1_126 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9903519668646997214140301311)) ec74239_1292_1_112

@[reducible] noncomputable def ec74239_1292_1_127 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_54

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


