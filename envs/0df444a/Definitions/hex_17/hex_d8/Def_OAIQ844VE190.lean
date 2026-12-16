-- Prove2me | Definitions.hex_17.hex_d8.Def_OAIQ844VE190
-- name    : OAIQ844VE190
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:12:12.487969+00:00
-- url     : https://prove2.me/theorems/17d83d77-fbdf-57de-b671-47ff6b32d657
-- title:
--   Definitions bundle OAIQ844VE190 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 791 declarations of OpenAI's Lean: 426 definitions and 365 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1052`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1070`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_174` and 386 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE171` and `OAIQ844VE172` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE207` and `OAIQ844VE208`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.PSeries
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
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8d.hex_c9.Def_OAIQ844VE171
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172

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
@[reducible] noncomputable def ec70422_1298_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_93 :
    Nat :=
  ec70422_1298_1_72 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_94 :
    Nat :=
  ec70422_1298_1_73 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_97 :
    Nat :=
  ec70422_1298_1_74 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_100 :
    Nat :=
  ec70422_1298_1_86 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_101 :
    Nat :=
  ec70422_1298_1_81 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_104 :
    Nat :=
  ec70422_1298_1_82 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_111 :
    Nat :=
  ec70422_1298_1_75 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_120 :
    Nat :=
  ec70422_1298_1_84 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_121 :
    Nat :=
  ec70422_1298_1_78 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_122 :
    Nat :=
  ec70422_1298_1_70 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_118

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_118

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_163 :
    Nat :=
  ec70422_1298_1_149 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_166 :
    Nat :=
  ec70422_1298_1_86 ec70422_1298_1_3

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_169 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1298_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_170 :
    Nat :=
  ec70422_1298_1_84 ec70422_1298_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_171 :
    Nat :=
  ec70422_1298_1_153 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_173 :
    Nat :=
  Nat.mul (nat_lit 405) ec70422_1298_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_174 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_1298_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_178 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_185 :
    Nat :=
  Nat.mul (nat_lit 1421) ec70422_1298_1_121

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_186 :
    Nat :=
  ec70422_1298_1_74 ec70422_1298_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_187 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_101

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_191 :
    Nat :=
  Nat.mul (nat_lit 9) ec70422_1298_1_94

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_198 :
    Nat :=
  ec70422_1298_1_128 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_203 :
    Nat :=
  ec70422_1298_1_147 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_205 :
    Nat :=
  ec70422_1298_1_81 ec70422_1298_1_17

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_206 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_208 :
    Nat :=
  ec70422_1298_1_72 ec70422_1298_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_210 :
    Nat :=
  ec70422_1298_1_155 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_212 :
    Nat :=
  ec70422_1298_1_75 ec70422_1298_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_217 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_121

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_221 :
    Nat :=
  ec70422_1298_1_129 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_232 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1298_1_170

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_239 :
    Nat :=
  ec70422_1298_1_149 ec70422_1298_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_249 :
    Nat :=
  ec70422_1298_1_147 ec70422_1298_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_255 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_256 :
    Nat :=
  Nat.mul (nat_lit 9) ec70422_1298_1_221

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_257 :
    Nat :=
  ec70422_1298_1_155 ec70422_1298_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_259 :
    Nat :=
  Nat.mul (nat_lit 1280) ec70422_1298_1_186

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_260 :
    Nat :=
  ec70422_1298_1_128 ec70422_1298_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_266 :
    Nat :=
  Nat.mul (nat_lit 7) ec70422_1298_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_276 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1298_1_171

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_284 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_291 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_294 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec70422_1298_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec70422_1298_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 404)) ec70422_1298_1_206

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1138)) ec70422_1298_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_308 :
    Nat :=
  ec70422_1298_1_153 ec70422_1298_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_311 :
    Nat :=
  ec70422_1298_1_128 ec70422_1298_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_316 :
    Nat :=
  ec70422_1298_1_155 ec70422_1298_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_318 :
    Nat :=
  ec70422_1298_1_149 ec70422_1298_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_325 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1298_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_326 :
    Nat :=
  Nat.mul (nat_lit 406) ec70422_1298_1_239

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_342 :
    Nat :=
  ec70422_1298_1_129 ec70422_1298_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_349 :
    Nat :=
  ec70422_1298_1_2 ec70422_1298_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_352 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1298_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_397 :
    Nat :=
  Nat.add ec70422_1298_1_191 ec70422_1298_1_205

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_405 :
    Nat :=
  Nat.add ec70422_1298_1_173 ec70422_1298_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_407 :
    Nat :=
  Nat.add ec70422_1298_1_260 ec70422_1298_1_198

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_410 :
    Nat :=
  Nat.add ec70422_1298_1_169 ec70422_1298_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_413 :
    Nat :=
  Nat.add ec70422_1298_1_259 ec70422_1298_1_185

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_426 :
    Nat :=
  Nat.add ec70422_1298_1_342 ec70422_1298_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_430 :
    Nat :=
  Nat.add ec70422_1298_1_256 ec70422_1298_1_249

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_445 :
    Nat :=
  Nat.add ec70422_1298_1_276 ec70422_1298_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_448 :
    Nat :=
  Nat.add ec70422_1298_1_325 ec70422_1298_1_266

omit [Fintype I] in
theorem ec70422_1298_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403

omit [Fintype I] in
theorem ec70422_1298_1_465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 ec70422_1298_1_58 ec70422_1298_1_403 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403

omit [Fintype I] in
theorem ec70422_1298_1_466 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403

omit [Fintype I] in
theorem ec70422_1298_1_469 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_459

omit [Fintype I] in
theorem ec70422_1298_1_470 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_459 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_459 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_473 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 405)) ec70422_1298_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_483 :
    Nat :=
  Nat.add ec70422_1298_1_352 ec70422_1298_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_501 :
    Nat :=
  ec70422_1298_1_13 ec70422_1298_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_510 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_511 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_513 :
    Nat :=
  ec70422_1298_1_510 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_514 :
    Nat :=
  ec70422_1298_1_511 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_515 :
    Nat :=
  Nat.add ec70422_1298_1_308 ec70422_1298_1_407

omit [Fintype I] in
theorem ec70422_1298_1_526 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_56 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)

omit [Fintype I] in
theorem ec70422_1298_1_528 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_56 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)

omit [Fintype I] in
theorem ec70422_1298_1_529 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) ec70422_1298_1_56 (ec70422_1298_1_486 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_533 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1298_1_513

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_534 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_536 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_539 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_514

omit [Fintype I] in
theorem ec70422_1298_1_540 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_525 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_525 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_525 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_525 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_543 :
    Nat :=
  Nat.add ec70422_1298_1_430 ec70422_1298_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_547 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_549 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_552 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 70310)) ec70422_1298_1_539

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_553 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_555 :
    Nat :=
  Nat.add ec70422_1298_1_549 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_557 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_99

omit [Fintype I] in
theorem ec70422_1298_1_560 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517

omit [Fintype I] in
theorem ec70422_1298_1_562 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 ec70422_1298_1_38 ec70422_1298_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521

omit [Fintype I] in
theorem ec70422_1298_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521

omit [Fintype I] in
theorem ec70422_1298_1_564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517

omit [Fintype I] in
theorem ec70422_1298_1_566 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_574 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_575 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_577 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_555

omit [Fintype I] in
theorem ec70422_1298_1_578 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530

omit [Fintype I] in
theorem ec70422_1298_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 ec70422_1298_1_55 ec70422_1298_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537

omit [Fintype I] in
theorem ec70422_1298_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537

omit [Fintype I] in
theorem ec70422_1298_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 ec70422_1298_1_42 ec70422_1298_1_530 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530

omit [Fintype I] in
theorem ec70422_1298_1_585 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530

omit [Fintype I] in
theorem ec70422_1298_1_587 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_588 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_589 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_590 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_591 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1298_1_574

omit [Fintype I] in
theorem ec70422_1298_1_592 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_581

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_593 :
    Nat :=
  ec70422_1298_1_589 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_595 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_575

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_596 :
    Nat :=
  ec70422_1298_1_588 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_597 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_242

omit [Fintype I] in
theorem ec70422_1298_1_598 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_581 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_581

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_599 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1298_1_575

omit [Fintype I] in
theorem ec70422_1298_1_600 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)

omit [Fintype I] in
theorem ec70422_1298_1_601 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_109 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)

omit [Fintype I] in
theorem ec70422_1298_1_603 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_109 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)

omit [Fintype I] in
theorem ec70422_1298_1_604 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) ec70422_1298_1_109 (ec70422_1298_1_542 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_607 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_608 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_609 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1298_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_610 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1298_1_597

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_611 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_612 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_1298_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_613 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec70422_1298_1_596

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_614 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_615 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_624 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_365

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_626 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_365

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_628 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_630 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_631 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 439789288161279)) ec70422_1298_1_607

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_633 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_636 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_638 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_639 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_107

omit [Fintype I] in
theorem ec70422_1298_1_642 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) ec70422_1298_1_92 (ec70422_1298_1_584 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)

omit [Fintype I] in
theorem ec70422_1298_1_644 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_92 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_645 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_646 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_194

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_647 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1298_1_636

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_649 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_398

omit [Fintype I] in
theorem ec70422_1298_1_650 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_92 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)

omit [Fintype I] in
theorem ec70422_1298_1_651 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_654 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_194

omit [Fintype I] in
theorem ec70422_1298_1_655 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_652 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_652 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_652 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_652 n)

omit [Fintype I] in
theorem ec70422_1298_1_656 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_652 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_652 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_652 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_652 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_658 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_662 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_667 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1298_1_654

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_668 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_672 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_673 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1298_1_646

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_675 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1298_1_645

omit [Fintype I] in
theorem ec70422_1298_1_699 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620

omit [Fintype I] in
theorem ec70422_1298_1_701 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 ec70422_1298_1_118 ec70422_1298_1_620 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620

omit [Fintype I] in
theorem ec70422_1298_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_706 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_713 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_714 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_336

omit [Fintype I] in
theorem ec70422_1298_1_715 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_719 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_433

omit [Fintype I] in
theorem ec70422_1298_1_721 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_705

omit [Fintype I] in
theorem ec70422_1298_1_725 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_705 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1298_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_705

omit [Fintype I] in
theorem ec70422_1298_1_726 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_705 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1298_1_705 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_705

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_732 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_734 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_737 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_361

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_738 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1298_1_719

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_739 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_361

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_743 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_384

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_744 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_460

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_746 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_460

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_747 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_384

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_749 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_750 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1298_1_746

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_751 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_479

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_752 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_479

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_753 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_758 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_759 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1298_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_760 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_765 :
    Nat :=
  ec70422_1298_1_511 ec70422_1298_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_766 :
    Nat :=
  ec70422_1298_1_510 ec70422_1298_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_770 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_771 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1298_1_758

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_772 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_773 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_774 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_776 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_777 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_461

omit [Fintype I] in
theorem ec70422_1298_1_778 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) d t :=
  fun (n : Real) ↦ ec70422_1298_1_188 (ec70422_1298_1_754 n)

omit [Fintype I] in
theorem ec70422_1298_1_779 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 ec70422_1298_1_8 ec70422_1298_1_292 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 ec70422_1298_1_8 ec70422_1298_1_33 ec70422_1298_1_292 ec70422_1298_1_465

omit [Fintype I] in
theorem ec70422_1298_1_784 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) ec70422_1298_1_108 (ec70422_1298_1_748 n) :=
  fun (n : Real) ↦ ec70422_1298_1_222 (ec70422_1298_1_748 n)

omit [Fintype I] in
theorem ec70422_1298_1_785 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_110 d) :=
  fun (n : Real) ↦ ec70422_1298_1_211 (ec70422_1298_1_754 n)

omit [Fintype I] in
theorem ec70422_1298_1_786 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110 d) :=
  fun (n : Real) ↦ ec70422_1298_1_179 (ec70422_1298_1_754 n)

omit [Fintype I] in
theorem ec70422_1298_1_787 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_108 d) :=
  fun (n : Real) ↦ ec70422_1298_1_201 (ec70422_1298_1_748 n)

omit [Fintype I] in
theorem ec70422_1298_1_788 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) ec70422_1298_1_110 (ec70422_1298_1_754 n) :=
  fun (n : Real) ↦ ec70422_1298_1_162 (ec70422_1298_1_754 n)

omit [Fintype I] in
theorem ec70422_1298_1_790 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_108 d) :=
  fun (n : Real) ↦ ec70422_1298_1_168 (ec70422_1298_1_748 n)

omit [Fintype I] in
theorem ec70422_1298_1_791 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) d t :=
  fun (n : Real) ↦ ec70422_1298_1_175 (ec70422_1298_1_748 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_794 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_797 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1298_1_776

omit [Fintype I] in
theorem ec70422_1298_1_799 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_783 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_783 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_801 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_484

omit [Fintype I] in
theorem ec70422_1298_1_803 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_783 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_783 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_783 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_783 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_806 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_807 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_808 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_809 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_810 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_811 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_812 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_814 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_815 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_550

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_816 :
    Nat :=
  Nat.add ec70422_1298_1_533 ec70422_1298_1_595

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_817 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_550

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_818 :
    Nat :=
  Nat.add ec70422_1298_1_536 ec70422_1298_1_599

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_819 :
    Nat :=
  Nat.add ec70422_1298_1_547 ec70422_1298_1_599

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_820 :
    Nat :=
  ec70422_1298_1_588 ec70422_1298_1_556

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_821 :
    Nat :=
  ec70422_1298_1_589 ec70422_1298_1_556

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_822 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1018)) ec70422_1298_1_816

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_825 :
    Nat :=
  Nat.add ec70422_1298_1_534 ec70422_1298_1_626

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_826 :
    Nat :=
  Nat.add ec70422_1298_1_553 ec70422_1298_1_599

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_828 :
    Nat :=
  Nat.add ec70422_1298_1_574 ec70422_1298_1_590

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_830 :
    Nat :=
  ec70422_1298_1_9 ec70422_1298_1_825

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_831 :
    Nat :=
  ec70422_1298_1_31 ec70422_1298_1_828

omit [Fintype I] in
theorem ec70422_1298_1_848 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) d t :=
  fun (n : Real) ↦ ec70422_1298_1_175 (ec70422_1298_1_824 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_853 :
    Nat :=
  Nat.add ec70422_1298_1_614 ec70422_1298_1_628

omit [Fintype I] in
theorem ec70422_1298_1_856 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) ec70422_1298_1_17 ec70422_1298_1_246 :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) ec70422_1298_1_17 (ec70422_1298_1_323 n) ec70422_1298_1_246 (ec70422_1298_1_529 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_858 :
    Nat :=
  Nat.add ec70422_1298_1_667 ec70422_1298_1_612

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_860 :
    Nat :=
  Nat.add ec70422_1298_1_630 ec70422_1298_1_647

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_861 :
    Nat :=
  Nat.add ec70422_1298_1_611 ec70422_1298_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_862 :
    Nat :=
  Nat.add ec70422_1298_1_706 ec70422_1298_1_609

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_863 :
    Nat :=
  Nat.add ec70422_1298_1_557 ec70422_1298_1_752

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_864 :
    Nat :=
  Nat.add ec70422_1298_1_639 ec70422_1298_1_646

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_865 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_860

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_866 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 393215)) ec70422_1298_1_858

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_867 :
    Nat :=
  Nat.add ec70422_1298_1_633 ec70422_1298_1_675

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_868 :
    Nat :=
  Nat.add ec70422_1298_1_615 ec70422_1298_1_737

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_869 :
    Nat :=
  Nat.add ec70422_1298_1_624 ec70422_1298_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_870 :
    Nat :=
  Nat.add ec70422_1298_1_732 ec70422_1298_1_608

omit [Fintype I] in
theorem ec70422_1298_1_871 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_58 (nat_lit 1)) :=
  ec70422_1298_1_466 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15360)) ec70422_1298_1_779

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_872 :
    Nat :=
  ec70422_1298_1_31 ec70422_1298_1_861

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_873 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399)) ec70422_1298_1_864

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_874 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_863

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_875 :
    Nat :=
  Nat.add ec70422_1298_1_591 ec70422_1298_1_750

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_876 :
    Nat :=
  Nat.add ec70422_1298_1_747 ec70422_1298_1_609

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_878 :
    Nat :=
  Nat.add ec70422_1298_1_610 ec70422_1298_1_744

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_879 :
    Nat :=
  Nat.add ec70422_1298_1_613 ec70422_1298_1_747

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_880 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_868

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_881 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_867

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_882 :
    Nat :=
  ec70422_1298_1_31 ec70422_1298_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_883 :
    Nat :=
  ec70422_1298_1_9 ec70422_1298_1_869

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_884 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553374)) ec70422_1298_1_879

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_885 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec70422_1298_1_875

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_886 :
    Nat :=
  Nat.add ec70422_1298_1_738 ec70422_1298_1_662

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_889 :
    Nat :=
  Nat.add ec70422_1298_1_638 ec70422_1298_1_765

omit [Fintype I] in
theorem ec70422_1298_1_890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 ec70422_1298_1_18 ec70422_1298_1_453 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 ec70422_1298_1_18 ec70422_1298_1_33 ec70422_1298_1_453 ec70422_1298_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_892 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_886

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_894 :
    Nat :=
  Nat.add ec70422_1298_1_714 ec70422_1298_1_747

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_898 :
    Nat :=
  ec70422_1298_1_32 ec70422_1298_1_894

omit [Fintype I] in
theorem ec70422_1298_1_899 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 ec70422_1298_1_30 ec70422_1298_1_238 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 ec70422_1298_1_30 ec70422_1298_1_408 ec70422_1298_1_238 ec70422_1298_1_580

omit [Fintype I] in
theorem ec70422_1298_1_900 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 ec70422_1298_1_3 ec70422_1298_1_271 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 ec70422_1298_1_3 ec70422_1298_1_408 ec70422_1298_1_271 ec70422_1298_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_901 :
    Nat :=
  Nat.add ec70422_1298_1_772 ec70422_1298_1_672

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_905 :
    Nat :=
  Nat.add ec70422_1298_1_658 ec70422_1298_1_773

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_906 :
    Nat :=
  Nat.add ec70422_1298_1_739 ec70422_1298_1_760

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_907 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_901

omit [Fintype I] in
theorem ec70422_1298_1_909 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) ec70422_1298_1_67 (ec70422_1298_1_478 n) :=
  fun (n : Real) ↦ ec70422_1298_1_600 n ec70422_1298_1_67 n (ec70422_1298_1_478 n) (ec70422_1298_1_604 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_910 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_905

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_911 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_906

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_912 :
    Nat :=
  Nat.add ec70422_1298_1_743 ec70422_1298_1_770

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_913 :
    Nat :=
  Nat.add ec70422_1298_1_771 ec70422_1298_1_753

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_914 :
    Nat :=
  Nat.add ec70422_1298_1_577 ec70422_1298_1_822

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_915 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_912

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_916 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec70422_1298_1_913

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_917 :
    Nat :=
  Nat.add ec70422_1298_1_811 ec70422_1298_1_673

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_918 :
    Nat :=
  Nat.add ec70422_1298_1_649 ec70422_1298_1_818

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_920 :
    Nat :=
  ec70422_1298_1_9 ec70422_1298_1_918

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_921 :
    Nat :=
  Nat.add ec70422_1298_1_668 ec70422_1298_1_826

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_922 :
    Nat :=
  Nat.add ec70422_1298_1_774 ec70422_1298_1_806

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_923 :
    Nat :=
  Nat.add ec70422_1298_1_777 ec70422_1298_1_794

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_924 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_921

omit [Fintype I] in
theorem ec70422_1298_1_926 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) ec70422_1298_1_61 (ec70422_1298_1_482 n) :=
  fun (n : Real) ↦ ec70422_1298_1_651 n ec70422_1298_1_61 ec70422_1298_1_152 (ec70422_1298_1_482 n) (ec70422_1298_1_642 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_927 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_922

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_928 :
    Nat :=
  Nat.add ec70422_1298_1_883 ec70422_1298_1_552

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_929 :
    Nat :=
  Nat.add ec70422_1298_1_766 ec70422_1298_1_819

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_932 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_929

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_934 :
    Nat :=
  Nat.add ec70422_1298_1_808 ec70422_1298_1_812

omit [Fintype I] in
theorem ec70422_1298_1_938 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 ec70422_1298_1_59 ec70422_1298_1_532 :=
  ec70422_1298_1_699 ec70422_1298_1_59 ec70422_1298_1_33 ec70422_1298_1_532 ec70422_1298_1_701

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_940 :
    Nat :=
  Nat.add ec70422_1298_1_810 ec70422_1298_1_821

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_941 :
    Nat :=
  Nat.add ec70422_1298_1_814 ec70422_1298_1_815

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_942 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_940

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_943 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_941

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_944 :
    Nat :=
  Nat.add ec70422_1298_1_878 ec70422_1298_1_734

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_945 :
    Nat :=
  ec70422_1298_1_31 ec70422_1298_1_944

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_946 :
    Nat :=
  Nat.add ec70422_1298_1_759 ec70422_1298_1_876

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_947 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec70422_1298_1_946

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_948 :
    Nat :=
  Nat.add ec70422_1298_1_797 ec70422_1298_1_862

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_949 :
    Nat :=
  Nat.add ec70422_1298_1_911 ec70422_1298_1_631

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_950 :
    Nat :=
  Nat.add ec70422_1298_1_751 ec70422_1298_1_889

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_951 :
    Nat :=
  ec70422_1298_1_32 ec70422_1298_1_948

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_952 :
    Nat :=
  Nat.add ec70422_1298_1_820 ec70422_1298_1_853

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_954 :
    Nat :=
  ec70422_1298_1_29 ec70422_1298_1_950

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_955 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_952

omit [Fintype I] in
theorem ec70422_1298_1_956 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) ec70422_1298_1_20 ec70422_1298_1_277 :=
  fun (n : Real) ↦ ec70422_1298_1_600 n ec70422_1298_1_20 (ec70422_1298_1_323 n) ec70422_1298_1_277 (ec70422_1298_1_909 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_957 :
    Nat :=
  Nat.add ec70422_1298_1_874 ec70422_1298_1_831

omit [Fintype I] in
theorem ec70422_1298_1_959 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) ec70422_1298_1_43 (ec70422_1298_1_623 n) :=
  fun (n : Real) ↦ ec70422_1298_1_778 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_623 n) (ec70422_1298_1_788 n)

omit [Fintype I] in
theorem ec70422_1298_1_960 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) ec70422_1298_1_41 (ec70422_1298_1_618 n) :=
  fun (n : Real) ↦ ec70422_1298_1_791 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_618 n) (ec70422_1298_1_784 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_962 :
    Nat :=
  Nat.add ec70422_1298_1_801 ec70422_1298_1_917

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_963 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_962

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_964 :
    Nat :=
  Nat.add ec70422_1298_1_865 ec70422_1298_1_873

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_966 :
    Nat :=
  Nat.add ec70422_1298_1_885 ec70422_1298_1_872

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_967 :
    Nat :=
  Nat.add ec70422_1298_1_809 ec70422_1298_1_923

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_968 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_967

omit [Fintype I] in
theorem ec70422_1298_1_969 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) ec70422_1298_1_24 ec70422_1298_1_275 :=
  fun (n : Real) ↦ ec70422_1298_1_651 n ec70422_1298_1_24 (ec70422_1298_1_323 n) ec70422_1298_1_275 (ec70422_1298_1_926 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_970 :
    Nat :=
  Nat.add ec70422_1298_1_892 ec70422_1298_1_881

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_972 :
    Nat :=
  Nat.add ec70422_1298_1_807 ec70422_1298_1_934

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_975 :
    Nat :=
  ec70422_1298_1_0 ec70422_1298_1_972

omit [Fintype I] in
theorem ec70422_1298_1_979 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 ec70422_1298_1_25 ec70422_1298_1_286 :=
  ec70422_1298_1_699 ec70422_1298_1_25 ec70422_1298_1_408 ec70422_1298_1_286 ec70422_1298_1_938

omit [Fintype I] in
theorem ec70422_1298_1_982 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_109 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_603 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70422_1298_1_956 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_983 :
    Nat :=
  Nat.add ec70422_1298_1_898 ec70422_1298_1_916

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_984 :
    Nat :=
  Nat.add ec70422_1298_1_915 ec70422_1298_1_910

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_986 :
    Nat :=
  Nat.add ec70422_1298_1_830 ec70422_1298_1_954

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_990 :
    Nat :=
  Nat.add ec70422_1298_1_882 ec70422_1298_1_945

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_991 :
    Nat :=
  Nat.add ec70422_1298_1_928 ec70422_1298_1_914

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_992 :
    Nat :=
  Nat.add ec70422_1298_1_920 ec70422_1298_1_924

omit [Fintype I] in
theorem ec70422_1298_1_994 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_92 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_644 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70422_1298_1_969 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_999 :
    Nat :=
  Nat.add ec70422_1298_1_942 ec70422_1298_1_927

omit [Fintype I] in
theorem ec70422_1298_1_1000 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_748 n) ec70422_1298_1_26 (ec70422_1298_1_389 n) :=
  fun (n : Real) ↦ ec70422_1298_1_791 n ec70422_1298_1_26 (ec70422_1298_1_440 n) (ec70422_1298_1_389 n) (ec70422_1298_1_960 n)

omit [Fintype I] in
theorem ec70422_1298_1_1001 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n) ec70422_1298_1_7 (ec70422_1298_1_387 n) :=
  fun (n : Real) ↦ ec70422_1298_1_778 n ec70422_1298_1_7 (ec70422_1298_1_440 n) (ec70422_1298_1_387 n) (ec70422_1298_1_959 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1002 :
    Nat :=
  Nat.add ec70422_1298_1_884 ec70422_1298_1_963

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1005 :
    Nat :=
  Nat.add ec70422_1298_1_947 ec70422_1298_1_951

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1007 :
    Nat :=
  Nat.add ec70422_1298_1_866 ec70422_1298_1_983

omit [Fintype I] in
theorem ec70422_1298_1_1012 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 (ec70422_1298_1_754 n)) (ec70422_1298_1_323 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_786 n (nat_lit 1) (ec70422_1298_1_323 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1298_1_1001 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1015 :
    Nat :=
  Nat.add ec70422_1298_1_970 ec70422_1298_1_957

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1016 :
    Nat :=
  Nat.add ec70422_1298_1_932 ec70422_1298_1_992

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1021 :
    Nat :=
  Nat.add ec70422_1298_1_975 ec70422_1298_1_968

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1023 :
    Nat :=
  Nat.add ec70422_1298_1_943 ec70422_1298_1_999

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1024 :
    Nat :=
  Nat.add ec70422_1298_1_907 ec70422_1298_1_1005

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1025 :
    Nat :=
  Nat.add ec70422_1298_1_990 ec70422_1298_1_966

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1026 :
    Nat :=
  Nat.add ec70422_1298_1_955 ec70422_1298_1_1002

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1028 :
    Nat :=
  Nat.add ec70422_1298_1_949 ec70422_1298_1_1007

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1030 :
    Nat :=
  Nat.add ec70422_1298_1_880 ec70422_1298_1_1021

omit [Fintype I] in
theorem ec70422_1298_1_1035 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_505 (ec70422_1298_1_1032 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)

omit [Fintype I] in
theorem ec70422_1298_1_1036 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)

omit [Fintype I] in
theorem ec70422_1298_1_1037 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)

omit [Fintype I] in
theorem ec70422_1298_1_1038 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)

omit [Fintype I] in
theorem ec70422_1298_1_1040 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1041 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1042 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1043 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1044 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1045 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1046 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1047 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1048 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1298_1_1039 n)

omit [Fintype I] in
theorem ec70422_1298_1_1050 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_408 ec70422_1298_1_575 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1298_1_408) (Nat.mul n_1 ec70422_1298_1_575) :=
  fun (n : Real) ↦ ec70422_1298_1_1042 n ec70422_1298_1_408 ec70422_1298_1_575

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1051 :
    Nat :=
  Nat.add ec70422_1298_1_964 ec70422_1298_1_1024

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1052 :
    Nat :=
  Nat.add ec70422_1298_1_991 ec70422_1298_1_1015

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1053 :
    Nat :=
  Nat.add ec70422_1298_1_986 ec70422_1298_1_1016

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1054 :
    Nat :=
  Nat.add ec70422_1298_1_984 ec70422_1298_1_1023

omit [Fintype I] in
theorem ec70422_1298_1_1059 :
    @LT.lt.{0} Real Real.instLT ec70422_1298_1_429 ec70422_1298_1_148 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537 (Nat.add ec70422_1298_1_284 ec70422_1298_1_174) ec70422_1298_1_429 ec70422_1298_1_148 (Nat.mul (nat_lit 10) ec70422_1298_1_212) (Nat.mul (nat_lit 7) ec70422_1298_1_93) (ec70422_1298_1_598 ec70422_1298_1_408 ec70422_1298_1_212 (nat_lit 10) (ec70422_1298_1_587 ec70422_1298_1_30 ec70422_1298_1_408 ec70422_1298_1_238 ec70422_1298_1_580)) (ec70422_1298_1_592 ec70422_1298_1_69 ec70422_1298_1_93 (nat_lit 7) (ec70422_1298_1_582 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_1298_1_899)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_581 ec70422_1298_1_423 ec70422_1298_1_137 ec70422_1298_1_284 ec70422_1298_1_174 (ec70422_1298_1_592 ec70422_1298_1_408 ec70422_1298_1_208 (nat_lit 100) (ec70422_1298_1_582 ec70422_1298_1_30 ec70422_1298_1_408 ec70422_1298_1_238 ec70422_1298_1_580)) (ec70422_1298_1_598 ec70422_1298_1_69 ec70422_1298_1_111 (nat_lit 70) (ec70422_1298_1_587 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_1298_1_899)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1060 :
    Nat :=
  Nat.add ec70422_1298_1_1030 ec70422_1298_1_1026

omit [Fintype I] in
theorem ec70422_1298_1_1062 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_390 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 (Nat.add ec70422_1298_1_301 ec70422_1298_1_396) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_390 (nat_lit 0) (ec70422_1298_1_91 ec70422_1298_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1298_1_570) (ec70422_1298_1_560 ec70422_1298_1_24 ec70422_1298_1_390 ec70422_1298_1_275 ec70422_1298_1_569) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_570 ec70422_1298_1_301 ec70422_1298_1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_570 ec70422_1298_1_209 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_570 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1298_1_570) (ec70422_1298_1_564 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1298_1_891) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1298_1_570 ec70422_1298_1_123 ec70422_1298_1_390 ec70422_1298_1_219 ec70422_1298_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_570 ec70422_1298_1_69 ec70422_1298_1_106 (nat_lit 10) (ec70422_1298_1_560 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1298_1_891)) (ec70422_1298_1_564 ec70422_1298_1_24 ec70422_1298_1_390 ec70422_1298_1_275 ec70422_1298_1_569) ec70422_1298_1_495))

omit [Fintype I] in
theorem ec70422_1298_1_1063 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_390 n ec70422_1298_1_1062 hn

omit [Fintype I] in
theorem ec70422_1298_1_1064 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec70422_1298_1_390 n hn ec70422_1298_1_1062

omit [Fintype I] in
theorem ec70422_1298_1_1065 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1298_1_57) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ (ec70422_1298_1_293 n).1 (ec70422_1298_1_1063 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1066 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_228 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1298_1_228 n) n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules n ec70422_1298_1_88).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec70422_1298_1_1063 n hn)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1068 :
    Nat :=
  Nat.add ec70422_1298_1_1025 ec70422_1298_1_1053

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1070 :
    Nat :=
  Nat.add ec70422_1298_1_1028 ec70422_1298_1_1054

omit [Fintype I] in
theorem ec70422_1298_1_1072 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)

omit [Fintype I] in
theorem ec70422_1298_1_1073 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)

omit [Fintype I] in
theorem ec70422_1298_1_1074 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)

omit [Fintype I] in
theorem ec70422_1298_1_1075 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_572 (ec70422_1298_1_1069 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)

omit [Fintype I] in
theorem ec70422_1298_1_1076 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1077 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1078 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1079 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1081 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1082 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1083 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1084 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_1071 n)

omit [Fintype I] in
theorem ec70422_1298_1_1085 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_69 ec70422_1298_1_593 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1298_1_69) (Nat.mul n_1 ec70422_1298_1_593) :=
  fun (n : Real) ↦ ec70422_1298_1_1078 n ec70422_1298_1_69 ec70422_1298_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1086 :
    Nat :=
  Nat.add ec70422_1298_1_1051 ec70422_1298_1_1060

omit [Fintype I] in
theorem ec70422_1298_1_1087 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_493 (ec70422_1298_1_1029 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_493 ec70422_1298_1_80 (ec70422_1298_1_1029 n) (ec70422_1298_1_1035 n)

omit [Fintype I] in
theorem ec70422_1298_1_1088 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1298_1_134 (ec70422_1298_1_323 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n) (Nat.add ec70422_1298_1_445 ec70422_1298_1_515) ec70422_1298_1_134 (ec70422_1298_1_323 n) (Nat.mul (nat_lit 9) ec70422_1298_1_198) (ec70422_1298_1_153 ec70422_1298_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_605 n) ec70422_1298_1_69 ec70422_1298_1_198 (nat_lit 9) (ec70422_1298_1_982 n)) (ec70422_1298_1_601 n ec70422_1298_1_20 (ec70422_1298_1_323 n) ec70422_1298_1_277 (ec70422_1298_1_909 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_605 n) ec70422_1298_1_445 ec70422_1298_1_515 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_605 n) ec70422_1298_1_123 n ec70422_1298_1_276 ec70422_1298_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_605 n) ec70422_1298_1_69 ec70422_1298_1_171 (nat_lit 10) (ec70422_1298_1_601 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70422_1298_1_956 n))) (ec70422_1298_1_603 n ec70422_1298_1_67 n (ec70422_1298_1_478 n) (ec70422_1298_1_604 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70422_1298_1_123 ec70422_1298_1_390 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1298_1_390 ec70422_1298_1_123 ec70422_1298_1_495) hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_605 n) n (ec70422_1298_1_346 n ec70422_1298_1_69) ec70422_1298_1_308 ec70422_1298_1_407 (ec70422_1298_1_601 n ec70422_1298_1_67 n (ec70422_1298_1_478 n) (ec70422_1298_1_604 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_605 n) (ec70422_1298_1_323 n) ec70422_1298_1_69 ec70422_1298_1_260 ec70422_1298_1_198 (ec70422_1298_1_603 n ec70422_1298_1_20 (ec70422_1298_1_323 n) ec70422_1298_1_277 (ec70422_1298_1_909 n)) (ec70422_1298_1_982 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor n).2))

omit [Fintype I] in
theorem ec70422_1298_1_1089 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_33 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521 (Nat.add ec70422_1298_1_297 ec70422_1298_1_405) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_33 (nat_lit 0) (ec70422_1298_1_82 ec70422_1298_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1298_1_561) (ec70422_1298_1_566 ec70422_1298_1_18 ec70422_1298_1_33 ec70422_1298_1_453 ec70422_1298_1_562) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_561 ec70422_1298_1_297 ec70422_1298_1_405 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_561 ec70422_1298_1_206 Bool.true (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_561 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_408 (nat_lit 0) ec70422_1298_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1298_1_561) (ec70422_1298_1_563 (nat_lit 1) ec70422_1298_1_408 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644)) ec70422_1298_1_890) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530 (Nat.add ec70422_1298_1_295 ec70422_1298_1_410) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_408 (nat_lit 0) (ec70422_1298_1_70 ec70422_1298_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1298_1_579) (ec70422_1298_1_585 ec70422_1298_1_3 ec70422_1298_1_408 ec70422_1298_1_271 ec70422_1298_1_583) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_579 ec70422_1298_1_295 ec70422_1298_1_410 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_579 ec70422_1298_1_178 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1298_1_579 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1298_1_579) (ec70422_1298_1_578 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec70422_1298_1_900) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_579 ec70422_1298_1_156 ec70422_1298_1_423 ec70422_1298_1_169 ec70422_1298_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_579 ec70422_1298_1_69 ec70422_1298_1_122 (nat_lit 69) (ec70422_1298_1_585 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec70422_1298_1_900)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_579 ec70422_1298_1_408 ec70422_1298_1_166 (nat_lit 100) (ec70422_1298_1_578 ec70422_1298_1_3 ec70422_1298_1_408 ec70422_1298_1_271 ec70422_1298_1_583)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1298_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec70422_1298_1_408) ec70422_1298_1_87 ec70422_1298_1_173 ec70422_1298_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1298_1_561 ec70422_1298_1_408 ec70422_1298_1_104 (nat_lit 405) (ec70422_1298_1_566 (nat_lit 1) ec70422_1298_1_408 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644)) ec70422_1298_1_890)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_561 ec70422_1298_1_33 ec70422_1298_1_170 (nat_lit 256) (ec70422_1298_1_563 ec70422_1298_1_18 ec70422_1298_1_33 ec70422_1298_1_453 ec70422_1298_1_562)) ec70422_1298_1_298.1))

omit [Fintype I] in
theorem ec70422_1298_1_1090 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_479 (ec70422_1298_1_1022 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_479 (ec70422_1298_1_674 n) (ec70422_1298_1_1022 n) (ec70422_1298_1_1087 n)

omit [Fintype I] in
theorem ec70422_1298_1_1091 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_440 n) :=
  fun (n : Real) ↦ ec70422_1298_1_180 (ec70422_1298_1_748 n) (Nat.add ec70422_1298_1_264 ec70422_1298_1_637) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_440 n) (nat_lit 0) ec70422_1298_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1298_1_783 n)) (ec70422_1298_1_787 n ec70422_1298_1_26 (ec70422_1298_1_440 n) (ec70422_1298_1_389 n) (ec70422_1298_1_960 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_803 n ec70422_1298_1_264 ec70422_1298_1_637 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_783 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_323 n) (nat_lit 0) ec70422_1298_1_167 (ec70422_1298_1_799 n) (ec70422_1298_1_790 n (nat_lit 1) (ec70422_1298_1_323 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1298_1_1000 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1298_1_227 n)).1) (ec70422_1298_1_803 n ec70422_1298_1_362 ec70422_1298_1_519 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_783 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_152 (nat_lit 0) ec70422_1298_1_319 (ec70422_1298_1_799 n) (ec70422_1298_1_790 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_618 n) (ec70422_1298_1_784 n)) ec70422_1298_1_678) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_783 n) (ec70422_1298_1_416 n) (ec70422_1298_1_440 n) ec70422_1298_1_435 ec70422_1298_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1298_1_783 n) (ec70422_1298_1_323 n) ec70422_1298_1_152 ec70422_1298_1_181 ec70422_1298_1_315 (ec70422_1298_1_787 n (nat_lit 1) (ec70422_1298_1_323 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1298_1_1000 n)) (ec70422_1298_1_787 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_618 n) (ec70422_1298_1_784 n))) (ec70422_1298_1_790 n ec70422_1298_1_26 (ec70422_1298_1_440 n) (ec70422_1298_1_389 n) (ec70422_1298_1_960 n)) (ec70422_1298_1_372 n))))

omit [Fintype I] in
theorem ec70422_1298_1_1092 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_323 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n) (Nat.add ec70422_1298_1_397 ec70422_1298_1_294) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_323 n) (nat_lit 0) (ec70422_1298_1_73 ec70422_1298_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1298_1_525 n)) (ec70422_1298_1_528 n ec70422_1298_1_17 (ec70422_1298_1_323 n) ec70422_1298_1_246 (ec70422_1298_1_529 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_525 n) ec70422_1298_1_397 ec70422_1298_1_294 Bool.true Bool.true (ec70422_1298_1_540 n ec70422_1298_1_134 (ec70422_1298_1_323 n) ec70422_1298_1_191 ec70422_1298_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_525 n) ec70422_1298_1_69 ec70422_1298_1_94 (nat_lit 9) (ec70422_1298_1_528 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec70422_1298_1_856 n))) (ec70422_1298_1_526 n ec70422_1298_1_17 (ec70422_1298_1_323 n) ec70422_1298_1_246 (ec70422_1298_1_529 n)) (ec70422_1298_1_1088 n hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_525 n) ec70422_1298_1_187 Bool.true (nat_lit 8) (ec70422_1298_1_540 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_525 n)) (ec70422_1298_1_526 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec70422_1298_1_856 n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit [Fintype I] in
theorem ec70422_1298_1_1093 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_323 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_228 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec70422_1298_1_323 n) (ec70422_1298_1_228 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor n).1 (ec70422_1298_1_1092 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1095 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_556 (ec70422_1298_1_1067 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_556 (ec70422_1298_1_489 n) (ec70422_1298_1_1067 n) (ec70422_1298_1_1075 n)

omit [Fintype I] in
theorem ec70422_1298_1_1096 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_460 (ec70422_1298_1_1020 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_460 ec70422_1298_1_36 (ec70422_1298_1_1020 n) (ec70422_1298_1_1090 n)

omit [Fintype I] in
theorem ec70422_1298_1_1097 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_447 (ec70422_1298_1_1013 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_447 ec70422_1298_1_34 (ec70422_1298_1_1013 n) (ec70422_1298_1_1096 n)

omit [Fintype I] in
theorem ec70422_1298_1_1098 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (ec70422_1298_1_4 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_433) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_433 (ec70422_1298_1_4 n) (ec70422_1298_1_1010 n) (ec70422_1298_1_1097 n)

omit [Fintype I] in
theorem ec70422_1298_1_1099 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_433 (ec70422_1298_1_1010 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_433 (ec70422_1298_1_4 n) (ec70422_1298_1_1010 n) (ec70422_1298_1_1097 n)

omit [Fintype I] in
theorem ec70422_1298_1_1100 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_550 (ec70422_1298_1_1061 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_550 (ec70422_1298_1_736 n) (ec70422_1298_1_1061 n) (ec70422_1298_1_1095 n)

omit [Fintype I] in
theorem ec70422_1298_1_1101 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_412 (ec70422_1298_1_1003 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_412 (ec70422_1298_1_402 n) (ec70422_1298_1_1003 n) (ec70422_1298_1_1099 n)

omit [Fintype I] in
theorem ec70422_1298_1_1102 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_398 (ec70422_1298_1_995 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_398 (ec70422_1298_1_463 n) (ec70422_1298_1_995 n) (ec70422_1298_1_1101 n)

omit [Fintype I] in
theorem ec70422_1298_1_1103 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_538 (ec70422_1298_1_1058 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_538 (ec70422_1298_1_742 n) (ec70422_1298_1_1058 n) (ec70422_1298_1_1100 n)

omit [Fintype I] in
theorem ec70422_1298_1_1104 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_381 (ec70422_1298_1_971 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_381 (ec70422_1298_1_586 n) (ec70422_1298_1_971 n) (ec70422_1298_1_1102 n)

omit [Fintype I] in
theorem ec70422_1298_1_1105 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_80 ec70422_1298_1_765 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_586 n) ec70422_1298_1_80) (Nat.add ec70422_1298_1_638 ec70422_1298_1_765) :=
  fun (n : Real) ↦ ec70422_1298_1_1046 n (ec70422_1298_1_586 n) ec70422_1298_1_80 ec70422_1298_1_638 ec70422_1298_1_765 (ec70422_1298_1_1036 n ec70422_1298_1_381 (ec70422_1298_1_586 n) (ec70422_1298_1_971 n) (ec70422_1298_1_1102 n))

omit [Fintype I] in
theorem ec70422_1298_1_1106 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_463 n)) ec70422_1298_1_675 → @Eq.{1} Real (ec70422_1298_1_586 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_463 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_633 ec70422_1298_1_675) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1048 n (ec70422_1298_1_586 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_463 n)) ec70422_1298_1_633 ec70422_1298_1_675 (ec70422_1298_1_1037 n ec70422_1298_1_381 (ec70422_1298_1_586 n) (ec70422_1298_1_971 n) (ec70422_1298_1_1102 n))

omit [Fintype I] in
theorem ec70422_1298_1_1108 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_302 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_365) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_365 (ec70422_1298_1_302 n) (ec70422_1298_1_958 n) (ec70422_1298_1_1104 n)

omit [Fintype I] in
theorem ec70422_1298_1_1109 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_365 (ec70422_1298_1_958 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_365 (ec70422_1298_1_302 n) (ec70422_1298_1_958 n) (ec70422_1298_1_1104 n)

omit [Fintype I] in
theorem ec70422_1298_1_1110 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (ec70422_1298_1_302 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_365) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_365 (ec70422_1298_1_302 n) (ec70422_1298_1_958 n) (ec70422_1298_1_1104 n)

omit [Fintype I] in
theorem ec70422_1298_1_1113 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (ec70422_1298_1_4 n) ec70422_1298_1_713 → @Eq.{1} Real (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_624 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1048 n (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) ec70422_1298_1_624 ec70422_1298_1_713 (ec70422_1298_1_1108 n)

omit [Fintype I] in
theorem ec70422_1298_1_1115 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec70422_1298_1_440 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec70422_1298_1_323 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_90 (ec70422_1298_1_440 n) (ec70422_1298_1_323 n) (ec70422_1298_1_1091 n) (ec70422_1298_1_182 (ec70422_1298_1_754 n) (Nat.add ec70422_1298_1_520 ec70422_1298_1_432) (ec70422_1298_1_440 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_323 n)) ec70422_1298_1_243 (Nat.mul (nat_lit 2) ec70422_1298_1_220) (ec70422_1298_1_786 n ec70422_1298_1_7 (ec70422_1298_1_440 n) (ec70422_1298_1_387 n) (ec70422_1298_1_959 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_792 n) (ec70422_1298_1_323 n) ec70422_1298_1_220 (nat_lit 2) (ec70422_1298_1_785 n (nat_lit 1) (ec70422_1298_1_323 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1298_1_1001 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_792 n) ec70422_1298_1_520 ec70422_1298_1_432 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1298_1_792 n) (ec70422_1298_1_440 n) (ec70422_1298_1_416 n) ec70422_1298_1_273 ec70422_1298_1_428 (ec70422_1298_1_785 n ec70422_1298_1_7 (ec70422_1298_1_440 n) (ec70422_1298_1_387 n) (ec70422_1298_1_959 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_792 n) (ec70422_1298_1_323 n) ec70422_1298_1_152 ec70422_1298_1_202 ec70422_1298_1_322 (ec70422_1298_1_1012 n) (ec70422_1298_1_786 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_623 n) (ec70422_1298_1_788 n))) (ec70422_1298_1_372 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_792 n) ec70422_1298_1_152 (ec70422_1298_1_323 n) ec70422_1298_1_327 ec70422_1298_1_202 (ec70422_1298_1_785 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_623 n) (ec70422_1298_1_788 n)) (ec70422_1298_1_1012 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n) (Nat.add ec70422_1298_1_426 ec70422_1298_1_543) ec70422_1298_1_152 (ec70422_1298_1_323 n) (ec70422_1298_1_147 ec70422_1298_1_61) (ec70422_1298_1_129 ec70422_1298_1_24) (ec70422_1298_1_644 n ec70422_1298_1_61 ec70422_1298_1_152 (ec70422_1298_1_482 n) (ec70422_1298_1_642 n)) (ec70422_1298_1_650 n ec70422_1298_1_24 (ec70422_1298_1_323 n) ec70422_1298_1_275 (ec70422_1298_1_926 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70422_1298_1_656 n ec70422_1298_1_426 ec70422_1298_1_543 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_652 n) ec70422_1298_1_152 ec70422_1298_1_69 ec70422_1298_1_342 ec70422_1298_1_203 (ec70422_1298_1_650 n ec70422_1298_1_61 ec70422_1298_1_152 (ec70422_1298_1_482 n) (ec70422_1298_1_642 n)) (ec70422_1298_1_994 n) ec70422_1298_1_548) (ec70422_1298_1_656 n ec70422_1298_1_430 ec70422_1298_1_349 Bool.true Bool.true (ec70422_1298_1_655 n ec70422_1298_1_134 (ec70422_1298_1_323 n) ec70422_1298_1_256 ec70422_1298_1_249 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_652 n) ec70422_1298_1_69 ec70422_1298_1_221 (nat_lit 9) (ec70422_1298_1_650 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70422_1298_1_969 n))) (ec70422_1298_1_644 n ec70422_1298_1_24 (ec70422_1298_1_323 n) ec70422_1298_1_275 (ec70422_1298_1_926 n)) (ec70422_1298_1_1088 n hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_652 n) ec70422_1298_1_291 Bool.true (nat_lit 7) (ec70422_1298_1_655 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_652 n)) (ec70422_1298_1_994 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit [Fintype I] in
theorem ec70422_1298_1_1116 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) ec70422_1298_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_320) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_320 ec70422_1298_1_411 (ec70422_1298_1_939 n) (ec70422_1298_1_1109 n)

omit [Fintype I] in
theorem ec70422_1298_1_1117 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_320) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_320 ec70422_1298_1_411 (ec70422_1298_1_939 n) (ec70422_1298_1_1109 n)

omit [Fintype I] in
theorem ec70422_1298_1_1118 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_320 (ec70422_1298_1_939 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_320 ec70422_1298_1_411 (ec70422_1298_1_939 n) (ec70422_1298_1_1109 n)

omit [Fintype I] in
theorem ec70422_1298_1_1121 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_516 (ec70422_1298_1_1057 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_516 (ec70422_1298_1_462 n) (ec70422_1298_1_1057 n) (ec70422_1298_1_1103 n)

omit [Fintype I] in
theorem ec70422_1298_1_1123 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (ec70422_1298_1_4 n) ec70422_1298_1_713 → @LE.le.{0} Real Real.instLE ec70422_1298_1_411 (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_611 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1040 n ec70422_1298_1_411 (ec70422_1298_1_4 n) ec70422_1298_1_611 ec70422_1298_1_713 (ec70422_1298_1_1117 n)

omit [Fintype I] in
theorem ec70422_1298_1_1124 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_242 (ec70422_1298_1_925 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_242 ec70422_1298_1_37 (ec70422_1298_1_925 n) (ec70422_1298_1_1118 n)

omit [Fintype I] in
theorem ec70422_1298_1_1125 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) ec70422_1298_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_242) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_242 ec70422_1298_1_37 (ec70422_1298_1_925 n) (ec70422_1298_1_1118 n)

omit [Fintype I] in
theorem ec70422_1298_1_1126 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_242) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_242 ec70422_1298_1_37 (ec70422_1298_1_925 n) (ec70422_1298_1_1118 n)

omit [Fintype I] in
theorem ec70422_1298_1_1127 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_586 n) ec70422_1298_1_80) (Nat.add ec70422_1298_1_638 ec70422_1298_1_765) :=
  fun (n : Real) ↦ ec70422_1298_1_1105 n (ec70422_1298_1_1036 n ec70422_1298_1_493 ec70422_1298_1_80 (ec70422_1298_1_1029 n) (ec70422_1298_1_1035 n))

omit [Fintype I] in
theorem ec70422_1298_1_1129 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1298_1_37)) (Nat.mul (nat_lit 1) ec70422_1298_1_597) :=
  fun (n : Real) ↦ ec70422_1298_1_1044 n ec70422_1298_1_37 ec70422_1298_1_597 (nat_lit 1) (ec70422_1298_1_1126 n)

omit [Fintype I] in
theorem ec70422_1298_1_1131 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_190 (ec70422_1298_1_888 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_190 ec70422_1298_1_408 (ec70422_1298_1_888 n) (ec70422_1298_1_1124 n)

omit [Fintype I] in
theorem ec70422_1298_1_1132 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_190) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_190 ec70422_1298_1_408 (ec70422_1298_1_888 n) (ec70422_1298_1_1124 n)

omit [Fintype I] in
theorem ec70422_1298_1_1133 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) ec70422_1298_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_190) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_190 ec70422_1298_1_408 (ec70422_1298_1_888 n) (ec70422_1298_1_1124 n)

omit [Fintype I] in
theorem ec70422_1298_1_1137 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_36) ec70422_1298_1_744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_83 ec70422_1298_1_36)) (Nat.add ec70422_1298_1_610 ec70422_1298_1_744) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1298_1_1039 n) ec70422_1298_1_83 ec70422_1298_1_36 ec70422_1298_1_610 ec70422_1298_1_744 (ec70422_1298_1_1129 n)

omit [Fintype I] in
theorem ec70422_1298_1_1138 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1298_1_408) (Nat.mul (nat_lit 1) ec70422_1298_1_575) :=
  fun (n : Real) ↦ ec70422_1298_1_1050 n (nat_lit 1) (ec70422_1298_1_1133 n)

omit [Fintype I] in
theorem ec70422_1298_1_1139 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1298_1_408) (Nat.mul (nat_lit 100) ec70422_1298_1_575) :=
  fun (n : Real) ↦ ec70422_1298_1_1050 n (nat_lit 100) (ec70422_1298_1_1133 n)

omit [Fintype I] in
theorem ec70422_1298_1_1140 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1298_1_408)) (Nat.mul (nat_lit 594) ec70422_1298_1_574) :=
  fun (n : Real) ↦ ec70422_1298_1_1044 n ec70422_1298_1_408 ec70422_1298_1_574 (nat_lit 594) (ec70422_1298_1_1132 n)

omit [Fintype I] in
theorem ec70422_1298_1_1141 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_99 (ec70422_1298_1_606 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_99 (ec70422_1298_1_745 n) (ec70422_1298_1_606 n) (ec70422_1298_1_1131 n)

omit [Fintype I] in
theorem ec70422_1298_1_1142 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_745 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_99) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_99 (ec70422_1298_1_745 n) (ec70422_1298_1_606 n) (ec70422_1298_1_1131 n)

omit [Fintype I] in
theorem ec70422_1298_1_1143 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_37 ec70422_1298_1_590 → @Eq.{1} Real ec70422_1298_1_37 ec70422_1298_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_574 ec70422_1298_1_590) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1043 n ec70422_1298_1_408 ec70422_1298_1_37 ec70422_1298_1_574 ec70422_1298_1_590 (ec70422_1298_1_1132 n)

omit [Fintype I] in
theorem ec70422_1298_1_1144 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (ec70422_1298_1_745 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_99) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_99 (ec70422_1298_1_745 n) (ec70422_1298_1_606 n) (ec70422_1298_1_1131 n)

omit [Fintype I] in
theorem ec70422_1298_1_1145 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_740 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_502) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_502 (ec70422_1298_1_740 n) (ec70422_1298_1_1056 n) (ec70422_1298_1_1121 n)

omit [Fintype I] in
theorem ec70422_1298_1_1146 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_740 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_502) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_502 (ec70422_1298_1_740 n) (ec70422_1298_1_1056 n) (ec70422_1298_1_1121 n)

omit [Fintype I] in
theorem ec70422_1298_1_1147 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_502 (ec70422_1298_1_1056 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_502 (ec70422_1298_1_740 n) (ec70422_1298_1_1056 n) (ec70422_1298_1_1121 n)

omit [Fintype I] in
theorem ec70422_1298_1_1148 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_63 (ec70422_1298_1_494 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_63 ec70422_1298_1_125 (ec70422_1298_1_494 n) (ec70422_1298_1_1141 n)

omit [Fintype I] in
theorem ec70422_1298_1_1149 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) ec70422_1298_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_63) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_63 ec70422_1298_1_125 (ec70422_1298_1_494 n) (ec70422_1298_1_1141 n)

omit [Fintype I] in
theorem ec70422_1298_1_1150 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_63) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_63 ec70422_1298_1_125 (ec70422_1298_1_494 n) (ec70422_1298_1_1141 n)

omit [Fintype I] in
theorem ec70422_1298_1_1151 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_79 ec70422_1298_1_750 → @LE.le.{0} Real Real.instLE ec70422_1298_1_424 ec70422_1298_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_591 ec70422_1298_1_750) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1040 n ec70422_1298_1_424 ec70422_1298_1_79 ec70422_1298_1_591 ec70422_1298_1_750 (ec70422_1298_1_1140 n)

omit [Fintype I] in
theorem ec70422_1298_1_1152 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_425 ec70422_1298_1_599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_745 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_553 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1046 n (ec70422_1298_1_745 n) ec70422_1298_1_425 ec70422_1298_1_553 ec70422_1298_1_599 (ec70422_1298_1_1144 n)

omit [Fintype I] in
theorem ec70422_1298_1_1153 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (ec70422_1298_1_674 n) ec70422_1298_1_752 → @Eq.{1} Real (ec70422_1298_1_745 n) (ec70422_1298_1_674 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_557 ec70422_1298_1_752) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1048 n (ec70422_1298_1_745 n) (ec70422_1298_1_674 n) ec70422_1298_1_557 ec70422_1298_1_752 (ec70422_1298_1_1142 n)

omit [Fintype I] in
theorem ec70422_1298_1_1155 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) ec70422_1298_1_27 ec70422_1298_1_285 :=
  fun (n : Real) ↦ ec70422_1298_1_1038 n ec70422_1298_1_27 (ec70422_1298_1_359 n) ec70422_1298_1_285 (ec70422_1298_1_1148 n)

omit [Fintype I] in
theorem ec70422_1298_1_1156 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (ec70422_1298_1_359 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 ec70422_1298_1_27) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n ec70422_1298_1_27 (ec70422_1298_1_359 n) ec70422_1298_1_285 (ec70422_1298_1_1148 n)

omit [Fintype I] in
theorem ec70422_1298_1_1157 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_359 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 ec70422_1298_1_27) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n ec70422_1298_1_27 (ec70422_1298_1_359 n) ec70422_1298_1_285 (ec70422_1298_1_1148 n)

omit [Fintype I] in
theorem ec70422_1298_1_1158 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq.{1} Real ec70422_1298_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_549 (nat_lit 0)) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1048 n ec70422_1298_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_549 (nat_lit 0) (ec70422_1298_1_1150 n)

omit [Fintype I] in
theorem ec70422_1298_1_1159 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_425 ec70422_1298_1_599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_125 ec70422_1298_1_425) (Nat.add ec70422_1298_1_547 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1046 n ec70422_1298_1_125 ec70422_1298_1_425 ec70422_1298_1_547 ec70422_1298_1_599 (ec70422_1298_1_1149 n)

omit [Fintype I] in
theorem ec70422_1298_1_1161 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_402 n) (ec70422_1298_1_53 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_738 ec70422_1298_1_662) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1043 n (ec70422_1298_1_53 n) (ec70422_1298_1_402 n) ec70422_1298_1_738 ec70422_1298_1_662 (ec70422_1298_1_1044 n (ec70422_1298_1_4 n) ec70422_1298_1_719 (nat_lit 8) (ec70422_1298_1_1037 n ec70422_1298_1_433 (ec70422_1298_1_4 n) (ec70422_1298_1_1010 n) (ec70422_1298_1_1097 n))) (ec70422_1298_1_1036 n ec70422_1298_1_412 (ec70422_1298_1_402 n) (ec70422_1298_1_1003 n) (ec70422_1298_1_1099 n))

omit [Fintype I] in
theorem ec70422_1298_1_1162 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_738 ec70422_1298_1_662) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1161 n (ec70422_1298_1_306 n)

omit [Fintype I] in
theorem ec70422_1298_1_1163 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_742 n) ec70422_1298_1_812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) (Nat.add ec70422_1298_1_808 ec70422_1298_1_812) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_740 n) (ec70422_1298_1_742 n) ec70422_1298_1_808 ec70422_1298_1_812 (ec70422_1298_1_1145 n)

omit [Fintype I] in
theorem ec70422_1298_1_1164 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) ec70422_1298_1_923 → @Eq.{1} Real (ec70422_1298_1_740 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_809 ec70422_1298_1_923) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_740 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) ec70422_1298_1_809 ec70422_1298_1_923 (ec70422_1298_1_1146 n)

omit [Fintype I] in
theorem ec70422_1298_1_1165 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_505 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_1037 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1917644)) (ec70422_1298_1_1155 n)

omit [Fintype I] in
theorem ec70422_1298_1_1166 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_505 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_1036 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1917644)) (ec70422_1298_1_1155 n)

omit [Fintype I] in
theorem ec70422_1298_1_1167 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_549 (nat_lit 0)) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1158 n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1298_1_1039 n))

omit [Fintype I] in
theorem ec70422_1298_1_1168 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_549 (nat_lit 0)) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1167 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit [Fintype I] in
theorem ec70422_1298_1_1169 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (ec70422_1298_1_302 n) ec70422_1298_1_626 → @LE.le.{0} Real Real.instLE (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_534 ec70422_1298_1_626) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1040 n (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) ec70422_1298_1_534 ec70422_1298_1_626 (ec70422_1298_1_1157 n)

omit [Fintype I] in
theorem ec70422_1298_1_1170 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_425 ec70422_1298_1_599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_359 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_536 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1046 n (ec70422_1298_1_359 n) ec70422_1298_1_425 ec70422_1298_1_536 ec70422_1298_1_599 (ec70422_1298_1_1156 n)

omit [Fintype I] in
theorem ec70422_1298_1_1171 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_908 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_497) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_497 (ec70422_1298_1_908 n) (ec70422_1298_1_1049 n) (ec70422_1298_1_1147 n)

omit [Fintype I] in
theorem ec70422_1298_1_1172 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_497 (ec70422_1298_1_1049 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_497 (ec70422_1298_1_908 n) (ec70422_1298_1_1049 n) (ec70422_1298_1_1147 n)

omit [Fintype I] in
theorem ec70422_1298_1_1176 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_886) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_886 Bool.false (nat_lit 6399) (ec70422_1298_1_1162 n)

omit [Fintype I] in
theorem ec70422_1298_1_1177 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_674 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_586 n) ec70422_1298_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_751 ec70422_1298_1_889) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1048 n (ec70422_1298_1_674 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_586 n) ec70422_1298_1_80) ec70422_1298_1_751 ec70422_1298_1_889 (ec70422_1298_1_1037 n ec70422_1298_1_479 (ec70422_1298_1_674 n) (ec70422_1298_1_1022 n) (ec70422_1298_1_1087 n)) (ec70422_1298_1_1127 n)

omit [Fintype I] in
theorem ec70422_1298_1_1178 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70422_1298_1_69)) (Nat.mul (nat_lit 69) ec70422_1298_1_513) :=
  fun (n : Real) ↦ ec70422_1298_1_1044 n ec70422_1298_1_69 ec70422_1298_1_513 (nat_lit 69) (ec70422_1298_1_1165 n)

omit [Fintype I] in
theorem ec70422_1298_1_1179 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_555) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_555 Bool.false (nat_lit 6399) (ec70422_1298_1_1168 n)

omit [Fintype I] in
theorem ec70422_1298_1_1182 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add (nat_lit 0) ec70422_1298_1_514) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1045 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_1039 n)) (ec70422_1298_1_1166 n)

omit [Fintype I] in
theorem ec70422_1298_1_1183 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add (nat_lit 0) ec70422_1298_1_514) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1182 n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1298_1_1185 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_423 ec70422_1298_1_595 → @LT.lt.{0} Real Real.instLT ec70422_1298_1_156 ec70422_1298_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_533 ec70422_1298_1_595) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1045 n ec70422_1298_1_156 ec70422_1298_1_423 ec70422_1298_1_533 ec70422_1298_1_595 (ec70422_1298_1_1178 n)

omit [Fintype I] in
theorem ec70422_1298_1_1186 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_822 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_577 ec70422_1298_1_822) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_577 ec70422_1298_1_822 Bool.false Bool.true (ec70422_1298_1_1179 n)

omit [Fintype I] in
theorem ec70422_1298_1_1187 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_881 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_892 ec70422_1298_1_881) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_892 ec70422_1298_1_881 Bool.false Bool.false (ec70422_1298_1_1176 n)

omit [Fintype I] in
theorem ec70422_1298_1_1190 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_411 ec70422_1298_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_732 ec70422_1298_1_608) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1043 n ec70422_1298_1_34 ec70422_1298_1_411 ec70422_1298_1_732 ec70422_1298_1_608 (ec70422_1298_1_1037 n ec70422_1298_1_447 ec70422_1298_1_34 (ec70422_1298_1_1013 n) (ec70422_1298_1_1096 n)) (ec70422_1298_1_1116 n)

omit [Fintype I] in
theorem ec70422_1298_1_1191 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_732 ec70422_1298_1_608) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1190 n ec70422_1298_1_452

omit [Fintype I] in
theorem ec70422_1298_1_1194 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_624 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1113 n (ec70422_1298_1_1098 n)

omit [Fintype I] in
theorem ec70422_1298_1_1195 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_745 n) (ec70422_1298_1_674 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_557 ec70422_1298_1_752) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1153 n (ec70422_1298_1_1036 n ec70422_1298_1_479 (ec70422_1298_1_674 n) (ec70422_1298_1_1022 n) (ec70422_1298_1_1087 n))

omit [Fintype I] in
theorem ec70422_1298_1_1196 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 70310)) ec70422_1298_1_539) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_539 Bool.true (nat_lit 70310) (ec70422_1298_1_1183 n)

omit [Fintype I] in
theorem ec70422_1298_1_1197 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_83 ec70422_1298_1_36)) (Nat.add ec70422_1298_1_610 ec70422_1298_1_744) :=
  fun (n : Real) ↦ ec70422_1298_1_1137 n (ec70422_1298_1_1037 n ec70422_1298_1_460 ec70422_1298_1_36 (ec70422_1298_1_1020 n) (ec70422_1298_1_1090 n))

omit [Fintype I] in
theorem ec70422_1298_1_1198 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) ec70422_1298_1_934 → @Eq.{1} Real (ec70422_1298_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_807 ec70422_1298_1_934) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) ec70422_1298_1_807 ec70422_1298_1_934 (ec70422_1298_1_1171 n)

omit [Fintype I] in
theorem ec70422_1298_1_1200 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 38399)) ec70422_1298_1_870) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_870 Bool.false (nat_lit 38399) (ec70422_1298_1_1191 n)

omit [Fintype I] in
theorem ec70422_1298_1_1202 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_484 (ec70422_1298_1_1034 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_484 (ec70422_1298_1_546 n) (ec70422_1298_1_1034 n) (ec70422_1298_1_1172 n)

omit [Fintype I] in
theorem ec70422_1298_1_1203 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_546 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_484) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_484 (ec70422_1298_1_546 n) (ec70422_1298_1_1034 n) (ec70422_1298_1_1172 n)

omit [Fintype I] in
theorem ec70422_1298_1_1204 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec70422_1298_1_411 (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_611 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1123 n (ec70422_1298_1_1098 n)

omit [Fintype I] in
theorem ec70422_1298_1_1205 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) ec70422_1298_1_34 ec70422_1298_1_734 → @Eq.{1} Real ec70422_1298_1_34 ec70422_1298_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_878 ec70422_1298_1_734) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1043 n ec70422_1298_1_247 ec70422_1298_1_34 ec70422_1298_1_878 ec70422_1298_1_734 (ec70422_1298_1_1197 n)

omit [Fintype I] in
theorem ec70422_1298_1_1207 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_624 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1194 n (ec70422_1298_1_1066 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1209 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_882 ec70422_1298_1_945) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_882 ec70422_1298_1_945 Bool.false Bool.false (ec70422_1298_1_1200 n)

omit [Fintype I] in
theorem ec70422_1298_1_1211 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec70422_1298_1_424 ec70422_1298_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_591 ec70422_1298_1_750) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1151 n (ec70422_1298_1_1042 n ec70422_1298_1_36 ec70422_1298_1_746 (nat_lit 256) (ec70422_1298_1_1036 n ec70422_1298_1_460 ec70422_1298_1_36 (ec70422_1298_1_1020 n) (ec70422_1298_1_1090 n)))

omit [Fintype I] in
theorem ec70422_1298_1_1212 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_591 ec70422_1298_1_750) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1211 n ec70422_1298_1_305

omit [Fintype I] in
theorem ec70422_1298_1_1214 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_586 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_463 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_633 ec70422_1298_1_675) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1106 n (ec70422_1298_1_1042 n (ec70422_1298_1_463 n) ec70422_1298_1_645 (nat_lit 2) (ec70422_1298_1_1036 n ec70422_1298_1_398 (ec70422_1298_1_463 n) (ec70422_1298_1_995 n) (ec70422_1298_1_1101 n)))

omit [Fintype I] in
theorem ec70422_1298_1_1215 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 12799)) ec70422_1298_1_869) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1041 n ec70422_1298_1_869 Bool.false (nat_lit 12799) (ec70422_1298_1_1207 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1216 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_633 ec70422_1298_1_675) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1214 n (ec70422_1298_1_522 n).2.1

omit [Fintype I] in
theorem ec70422_1298_1_1218 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_611 ec70422_1298_1_713) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1204 n (ec70422_1298_1_1064 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1220 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 149)) ec70422_1298_1_875) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_875 Bool.false (nat_lit 149) (ec70422_1298_1_1212 n)

omit [Fintype I] in
theorem ec70422_1298_1_1221 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_461 (ec70422_1298_1_1031 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_461 (ec70422_1298_1_375 n) (ec70422_1298_1_1031 n) (ec70422_1298_1_1202 n)

omit [Fintype I] in
theorem ec70422_1298_1_1222 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_375 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_461) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_461 (ec70422_1298_1_375 n) (ec70422_1298_1_1031 n) (ec70422_1298_1_1202 n)

omit [Fintype I] in
theorem ec70422_1298_1_1223 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_375 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_461) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_461 (ec70422_1298_1_375 n) (ec70422_1298_1_1031 n) (ec70422_1298_1_1202 n)

omit [Fintype I] in
theorem ec70422_1298_1_1224 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_867) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_867 Bool.false (nat_lit 6399) (ec70422_1298_1_1216 n)

omit [Fintype I] in
theorem ec70422_1298_1_1225 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_552 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_883 ec70422_1298_1_552) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_883 ec70422_1298_1_552 Bool.false Bool.true (ec70422_1298_1_1215 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1226 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 38399)) ec70422_1298_1_861) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1041 n ec70422_1298_1_861 Bool.false (nat_lit 38399) (ec70422_1298_1_1218 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1229 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_557 ec70422_1298_1_752) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1195 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1298_1_736 n) (ec70422_1298_1_653 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec70422_1298_1_736 n) (ec70422_1298_1_735 n) (ec70422_1298_1_653 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec70422_1298_1_735 n) (ec70422_1298_1_736 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec70422_1298_1_736 n) (ec70422_1298_1_735 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec70422_1298_1_223 (ec70422_1298_1_565 n) (ec70422_1298_1_567 n) (ec70422_1298_1_736 n) (ec70422_1298_1_735 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1298_1_385 (ec70422_1298_1_565 n)) (ec70422_1298_1_736 n) (ec70422_1298_1_780 n) (ec70422_1298_1_241 (ec70422_1298_1_565 n) ec70422_1298_1_421 (ec70422_1298_1_659 n) (ec70422_1298_1_780 n) ec70422_1298_1_288 (ec70422_1298_1_571 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec70422_1298_1_565 n) ec70422_1298_1_421 ec70422_1298_1_69 ec70422_1298_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right ec70422_1298_1_421))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1298_1_565 n) ec70422_1298_1_223 (ec70422_1298_1_659 n) ec70422_1298_1_421 (ec70422_1298_1_780 n) (ec70422_1298_1_571 n) ec70422_1298_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec70422_1298_1_565 n) ec70422_1298_1_69 ec70422_1298_1_421 ec70422_1298_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left ec70422_1298_1_421)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1298_1_735 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec70422_1298_1_417 n) ec70422_1298_1_50)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1298_1_567 n) ec70422_1298_1_223 ec70422_1298_1_33 (ec70422_1298_1_735 n) (ec70422_1298_1_653 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1298_1_627 n ec70422_1298_1_223) (ec70422_1298_1_735 n) (ec70422_1298_1_789 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1298_1_567 n) ec70422_1298_1_223 (ec70422_1298_1_663 n) ec70422_1298_1_421 (ec70422_1298_1_789 n) (ec70422_1298_1_573 n) ec70422_1298_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec70422_1298_1_223 (ec70422_1298_1_663 n) ec70422_1298_1_69 (ec70422_1298_1_663 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70422_1298_1_663 n)))) (ec70422_1298_1_241 (ec70422_1298_1_567 n) ec70422_1298_1_421 (ec70422_1298_1_663 n) (ec70422_1298_1_789 n) ec70422_1298_1_288 (ec70422_1298_1_573 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec70422_1298_1_223 ec70422_1298_1_69 (ec70422_1298_1_663 n) (ec70422_1298_1_663 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1298_1_663 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1298_1_653 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec70422_1298_1_145 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70422_1298_1_52)))))

omit [Fintype I] in
theorem ec70422_1298_1_1231 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_885 ec70422_1298_1_872) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_885 ec70422_1298_1_872 Bool.false Bool.false (ec70422_1298_1_1220 n)

omit [Fintype I] in
theorem ec70422_1298_1_1232 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_863) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_863 Bool.false (nat_lit 6399) (ec70422_1298_1_1229 n)

omit [Fintype I] in
theorem ec70422_1298_1_1233 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_375 n))) (Nat.mul (nat_lit 65536) ec70422_1298_1_776) :=
  fun (n : Real) ↦ ec70422_1298_1_1081 n (ec70422_1298_1_375 n) ec70422_1298_1_776 (nat_lit 65536) (ec70422_1298_1_1223 n)

omit [Fintype I] in
theorem ec70422_1298_1_1234 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_546 n) ec70422_1298_1_794 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) (Nat.add ec70422_1298_1_777 ec70422_1298_1_794) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_375 n) (ec70422_1298_1_546 n) ec70422_1298_1_777 ec70422_1298_1_794 (ec70422_1298_1_1222 n)

omit [Fintype I] in
theorem ec70422_1298_1_1235 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_751 ec70422_1298_1_889) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1177 n ((ec70422_1298_1_621 n).2.2.2.2.2.2.2.2.2.2.1 ((ec70422_1298_1_621 n).1 ((ec70422_1298_1_522 n).1 (ec70422_1298_1_1091 n)) ec70422_1298_1_1089))

omit [Fintype I] in
theorem ec70422_1298_1_1238 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_446 (ec70422_1298_1_1014 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_446 (ec70422_1298_1_902 n) (ec70422_1298_1_1014 n) (ec70422_1298_1_1221 n)

omit [Fintype I] in
theorem ec70422_1298_1_1239 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_831 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_874 ec70422_1298_1_831) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_874 ec70422_1298_1_831 Bool.false Bool.false (ec70422_1298_1_1232 n)

omit [Fintype I] in
theorem ec70422_1298_1_1240 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_950) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_950 Bool.false (nat_lit 6399) (ec70422_1298_1_1235 n)

omit [Fintype I] in
theorem ec70422_1298_1_1241 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) ec70422_1298_1_862 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_375 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_797 ec70422_1298_1_862) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_375 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) ec70422_1298_1_797 ec70422_1298_1_862 (ec70422_1298_1_1233 n)

omit [Fintype I] in
theorem ec70422_1298_1_1243 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_404 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_419) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_419 (ec70422_1298_1_404 n) (ec70422_1298_1_1009 n) (ec70422_1298_1_1238 n)

omit [Fintype I] in
theorem ec70422_1298_1_1245 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_419 (ec70422_1298_1_1009 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_419 (ec70422_1298_1_404 n) (ec70422_1298_1_1009 n) (ec70422_1298_1_1238 n)

omit [Fintype I] in
theorem ec70422_1298_1_1246 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_34 ec70422_1298_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_878 ec70422_1298_1_734) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1205 n (ec70422_1298_1_1036 n ec70422_1298_1_447 ec70422_1298_1_34 (ec70422_1298_1_1013 n) (ec70422_1298_1_1096 n))

omit [Fintype I] in
theorem ec70422_1298_1_1247 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_878 ec70422_1298_1_734) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1246 n ec70422_1298_1_303

omit [Fintype I] in
theorem ec70422_1298_1_1249 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) (Nat.add ec70422_1298_1_808 ec70422_1298_1_812) :=
  fun (n : Real) ↦ ec70422_1298_1_1163 n (ec70422_1298_1_1073 n ec70422_1298_1_538 (ec70422_1298_1_742 n) (ec70422_1298_1_1058 n) (ec70422_1298_1_1100 n))

omit [Fintype I] in
theorem ec70422_1298_1_1250 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 38399)) ec70422_1298_1_944) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_944 Bool.false (nat_lit 38399) (ec70422_1298_1_1247 n)

omit [Fintype I] in
theorem ec70422_1298_1_1251 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_895 n) ec70422_1298_1_672 → @LT.lt.{0} Real Real.instLT (ec70422_1298_1_404 n) (ec70422_1298_1_895 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_772 ec70422_1298_1_672) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n (ec70422_1298_1_404 n) (ec70422_1298_1_895 n) ec70422_1298_1_772 ec70422_1298_1_672 (ec70422_1298_1_1243 n)

omit [Fintype I] in
theorem ec70422_1298_1_1252 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_37 ec70422_1298_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_574 ec70422_1298_1_590) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1143 n (ec70422_1298_1_1125 n)

omit [Fintype I] in
theorem ec70422_1298_1_1253 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_574 ec70422_1298_1_590) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1252 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit [Fintype I] in
theorem ec70422_1298_1_1254 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_409 (ec70422_1298_1_1004 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_409 (ec70422_1298_1_4 n) (ec70422_1298_1_1004 n) (ec70422_1298_1_1245 n)

omit [Fintype I] in
theorem ec70422_1298_1_1257 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_534 ec70422_1298_1_626) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1169 n (ec70422_1298_1_1110 n)

omit [Fintype I] in
theorem ec70422_1298_1_1259 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 38399)) ec70422_1298_1_828) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_828 Bool.false (nat_lit 38399) (ec70422_1298_1_1253 n)

omit [Fintype I] in
theorem ec70422_1298_1_1261 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_394 (ec70422_1298_1_998 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_394 (ec70422_1298_1_402 n) (ec70422_1298_1_998 n) (ec70422_1298_1_1254 n)

omit [Fintype I] in
theorem ec70422_1298_1_1262 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_402 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_394) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_394 (ec70422_1298_1_402 n) (ec70422_1298_1_998 n) (ec70422_1298_1_1254 n)

omit [Fintype I] in
theorem ec70422_1298_1_1266 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_745 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_553 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1152 n (ec70422_1298_1_1138 n)

omit [Fintype I] in
theorem ec70422_1298_1_1267 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_125 ec70422_1298_1_425) (Nat.add ec70422_1298_1_547 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1159 n (ec70422_1298_1_1138 n)

omit [Fintype I] in
theorem ec70422_1298_1_1269 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_402 n))) (Nat.mul (nat_lit 65536) ec70422_1298_1_749) :=
  fun (n : Real) ↦ ec70422_1298_1_1081 n (ec70422_1298_1_402 n) ec70422_1298_1_749 (nat_lit 65536) (ec70422_1298_1_1262 n)

omit [Fintype I] in
theorem ec70422_1298_1_1271 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_384) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_384 (ec70422_1298_1_388 n) (ec70422_1298_1_989 n) (ec70422_1298_1_1261 n)

omit [Fintype I] in
theorem ec70422_1298_1_1272 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_384 (ec70422_1298_1_989 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_384 (ec70422_1298_1_388 n) (ec70422_1298_1_989 n) (ec70422_1298_1_1261 n)

omit [Fintype I] in
theorem ec70422_1298_1_1273 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1039 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_359 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_536 ec70422_1298_1_599) :=
  fun (n : Real) ↦ ec70422_1298_1_1170 n (ec70422_1298_1_1138 n)

omit [Fintype I] in
theorem ec70422_1298_1_1274 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_534 ec70422_1298_1_626) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1257 n (ec70422_1298_1_1093 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1275 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 12799)) ec70422_1298_1_825) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1041 n ec70422_1298_1_825 Bool.false (nat_lit 12799) (ec70422_1298_1_1274 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1276 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) ec70422_1298_1_876 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_402 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_759 ec70422_1298_1_876) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_402 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) ec70422_1298_1_759 ec70422_1298_1_876 (ec70422_1298_1_1269 n)

omit [Fintype I] in
theorem ec70422_1298_1_1277 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_150 ec70422_1298_1_609 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) (Nat.add ec70422_1298_1_747 ec70422_1298_1_609) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_388 n) ec70422_1298_1_150 ec70422_1298_1_747 ec70422_1298_1_609 (ec70422_1298_1_1271 n)

omit [Fintype I] in
theorem ec70422_1298_1_1279 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT ec70422_1298_1_156 ec70422_1298_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_533 ec70422_1298_1_595) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1185 n (ec70422_1298_1_1139 n)

omit [Fintype I] in
theorem ec70422_1298_1_1280 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_533 ec70422_1298_1_595) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1279 n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit [Fintype I] in
theorem ec70422_1298_1_1281 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_361 (ec70422_1298_1_978 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_361 (ec70422_1298_1_302 n) (ec70422_1298_1_978 n) (ec70422_1298_1_1272 n)

omit [Fintype I] in
theorem ec70422_1298_1_1283 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_302 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_361) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_361 (ec70422_1298_1_302 n) (ec70422_1298_1_978 n) (ec70422_1298_1_1272 n)

omit [Fintype I] in
theorem ec70422_1298_1_1284 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_830 ec70422_1298_1_954) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_830 ec70422_1298_1_954 Bool.false Bool.false (ec70422_1298_1_1275 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1285 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT ec70422_1298_1_80 (ec70422_1298_1_196 ec70422_1298_1_425) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_766 ec70422_1298_1_819) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1045 n ec70422_1298_1_80 (ec70422_1298_1_196 ec70422_1298_1_425) ec70422_1298_1_766 ec70422_1298_1_819 (ec70422_1298_1_1037 n ec70422_1298_1_493 ec70422_1298_1_80 (ec70422_1298_1_1029 n) (ec70422_1298_1_1035 n)) (ec70422_1298_1_1267 n)

omit [Fintype I] in
theorem ec70422_1298_1_1286 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 1018)) ec70422_1298_1_816) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_816 Bool.true (nat_lit 1018) (ec70422_1298_1_1280 n)

omit [Fintype I] in
theorem ec70422_1298_1_1288 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_347 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_336) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_336 (ec70422_1298_1_347 n) (ec70422_1298_1_965 n) (ec70422_1298_1_1281 n)

omit [Fintype I] in
theorem ec70422_1298_1_1290 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_336 (ec70422_1298_1_965 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_336 (ec70422_1298_1_347 n) (ec70422_1298_1_965 n) (ec70422_1298_1_1281 n)

omit [Fintype I] in
theorem ec70422_1298_1_1291 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_150 ec70422_1298_1_609 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) (Nat.add ec70422_1298_1_706 ec70422_1298_1_609) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_347 n) ec70422_1298_1_150 ec70422_1298_1_706 ec70422_1298_1_609 (ec70422_1298_1_1288 n)

omit [Fintype I] in
theorem ec70422_1298_1_1292 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n))) (Nat.mul (nat_lit 2) ec70422_1298_1_817) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759159314023200) ec70422_1298_1_572 (Nat.add (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec70422_1298_1_817) ec70422_1298_1_747)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) s → @LE.le.{0} Real Real.instLE (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) ec70422_1298_1_747 (Nat.mul (nat_lit 2) ec70422_1298_1_817) (ec70422_1298_1_1271 n)

omit [Fintype I] in
theorem ec70422_1298_1_1294 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_895 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_231) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_231 (ec70422_1298_1_895 n) (ec70422_1298_1_823 n) (ec70422_1298_1_1290 n)

omit [Fintype I] in
theorem ec70422_1298_1_1296 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_231 (ec70422_1298_1_823 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_231 (ec70422_1298_1_895 n) (ec70422_1298_1_823 n) (ec70422_1298_1_1290 n)

omit [Fintype I] in
theorem ec70422_1298_1_1298 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) ec70422_1298_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_194) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_194 ec70422_1298_1_408 (ec70422_1298_1_664 n) (ec70422_1298_1_1296 n)

omit [Fintype I] in
theorem ec70422_1298_1_1299 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_194 (ec70422_1298_1_664 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_194 ec70422_1298_1_408 (ec70422_1298_1_664 n) (ec70422_1298_1_1296 n)

omit [Fintype I] in
theorem ec70422_1298_1_1301 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_402 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_745 n) ec70422_1298_1_425) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_668 ec70422_1298_1_826) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1040 n (ec70422_1298_1_402 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_745 n) ec70422_1298_1_425) ec70422_1298_1_668 ec70422_1298_1_826 (ec70422_1298_1_1037 n ec70422_1298_1_412 (ec70422_1298_1_402 n) (ec70422_1298_1_1003 n) (ec70422_1298_1_1099 n)) (ec70422_1298_1_1266 n)

omit [Fintype I] in
theorem ec70422_1298_1_1302 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_107 (ec70422_1298_1_568 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_107 ec70422_1298_1_37 (ec70422_1298_1_568 n) (ec70422_1298_1_1299 n)

omit [Fintype I] in
theorem ec70422_1298_1_1303 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) ec70422_1298_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_107) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_107 ec70422_1298_1_37 (ec70422_1298_1_568 n) (ec70422_1298_1_1299 n)

omit [Fintype I] in
theorem ec70422_1298_1_1304 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_107) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_107 ec70422_1298_1_37 (ec70422_1298_1_568 n) (ec70422_1298_1_1299 n)

omit [Fintype I] in
theorem ec70422_1298_1_1307 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_892 ec70422_1298_1_881) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1187 n (ec70422_1298_1_1224 n)

omit [Fintype I] in
theorem ec70422_1298_1_1308 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_883 ec70422_1298_1_552) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1225 n hn (ec70422_1298_1_1196 n)

omit [Fintype I] in
theorem ec70422_1298_1_1309 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_40 (ec70422_1298_1_491 n) :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_40 ec70422_1298_1_35 (ec70422_1298_1_491 n) (ec70422_1298_1_1302 n)

omit [Fintype I] in
theorem ec70422_1298_1_1310 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) ec70422_1298_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_40) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_40 ec70422_1298_1_35 (ec70422_1298_1_491 n) (ec70422_1298_1_1302 n)

omit [Fintype I] in
theorem ec70422_1298_1_1311 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_40) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_40 ec70422_1298_1_35 (ec70422_1298_1_491 n) (ec70422_1298_1_1302 n)

omit [Fintype I] in
theorem ec70422_1298_1_1312 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_37) (Nat.mul (nat_lit 2) ec70422_1298_1_636) :=
  fun (n : Real) ↦ ec70422_1298_1_1078 n ec70422_1298_1_37 ec70422_1298_1_636 (nat_lit 2) (ec70422_1298_1_1303 n)

omit [Fintype I] in
theorem ec70422_1298_1_1313 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_408 ec70422_1298_1_646 → @Eq.{1} Real ec70422_1298_1_37 ec70422_1298_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_639 ec70422_1298_1_646) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n ec70422_1298_1_37 ec70422_1298_1_408 ec70422_1298_1_639 ec70422_1298_1_646 (ec70422_1298_1_1304 n)

omit [Fintype I] in
theorem ec70422_1298_1_1315 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_970 ec70422_1298_1_957) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_970 ec70422_1298_1_957 Bool.false Bool.false (ec70422_1298_1_1307 n)

omit [Fintype I] in
theorem ec70422_1298_1_1316 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_463 n) (ec70422_1298_1_373 n ec70422_1298_1_425) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_649 ec70422_1298_1_818) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1040 n (ec70422_1298_1_463 n) (ec70422_1298_1_373 n ec70422_1298_1_425) ec70422_1298_1_649 ec70422_1298_1_818 (ec70422_1298_1_1037 n ec70422_1298_1_398 (ec70422_1298_1_463 n) (ec70422_1298_1_995 n) (ec70422_1298_1_1101 n)) (ec70422_1298_1_1273 n)

omit [Fintype I] in
theorem ec70422_1298_1_1317 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_766 ec70422_1298_1_819) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1285 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) ec70422_1298_1_33 ec70422_1298_1_69 ec70422_1298_1_1089 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403 (Nat.add ec70422_1298_1_413 ec70422_1298_1_304) ec70422_1298_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_69) (ec70422_1298_1_78 ec70422_1298_1_8) (Nat.mul (nat_lit 2) ec70422_1298_1_97) (ec70422_1298_1_466 ec70422_1298_1_8 ec70422_1298_1_33 ec70422_1298_1_292 ec70422_1298_1_465) (ec70422_1298_1_469 ec70422_1298_1_69 ec70422_1298_1_97 (nat_lit 2) (ec70422_1298_1_458 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15360)) ec70422_1298_1_779)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_459 ec70422_1298_1_413 ec70422_1298_1_304 Bool.true Bool.true (ec70422_1298_1_470 ec70422_1298_1_71 ec70422_1298_1_136 ec70422_1298_1_259 ec70422_1298_1_185 (ec70422_1298_1_469 ec70422_1298_1_33 ec70422_1298_1_186 (nat_lit 1280) (ec70422_1298_1_458 ec70422_1298_1_8 ec70422_1298_1_33 ec70422_1298_1_292 ec70422_1298_1_465)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1298_1_459 ec70422_1298_1_69 ec70422_1298_1_121 (nat_lit 1421) ec70422_1298_1_871) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620 (Nat.add ec70422_1298_1_473 ec70422_1298_1_501) ec70422_1298_1_71 ec70422_1298_1_136 (Nat.mul (nat_lit 1280) ec70422_1298_1_318) (Nat.mul (nat_lit 1421) ec70422_1298_1_210) (ec70422_1298_1_725 ec70422_1298_1_33 ec70422_1298_1_318 (nat_lit 1280) (ec70422_1298_1_704 ec70422_1298_1_59 ec70422_1298_1_33 ec70422_1298_1_532 ec70422_1298_1_701)) (ec70422_1298_1_721 ec70422_1298_1_69 ec70422_1298_1_210 (nat_lit 1421) (ec70422_1298_1_715 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec70422_1298_1_979)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1298_1_705 ec70422_1298_1_473 ec70422_1298_1_501 Bool.true Bool.false (ec70422_1298_1_726 ec70422_1298_1_448 Bool.true (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1298_1_705 ec70422_1298_1_429 ec70422_1298_1_148 ec70422_1298_1_325 ec70422_1298_1_266 (ec70422_1298_1_721 ec70422_1298_1_408 ec70422_1298_1_257 (nat_lit 10) (ec70422_1298_1_715 ec70422_1298_1_25 ec70422_1298_1_408 ec70422_1298_1_286 ec70422_1298_1_938)) (ec70422_1298_1_725 ec70422_1298_1_69 ec70422_1298_1_163 (nat_lit 7) (ec70422_1298_1_704 (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec70422_1298_1_979)) ec70422_1298_1_1059)) (ec70422_1298_1_726 ec70422_1298_1_483 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1298_1_705 ec70422_1298_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70422_1298_1_408) ec70422_1298_1_352 ec70422_1298_1_326 (ec70422_1298_1_721 ec70422_1298_1_33 ec70422_1298_1_316 (nat_lit 256) (ec70422_1298_1_715 ec70422_1298_1_59 ec70422_1298_1_33 ec70422_1298_1_532 ec70422_1298_1_701)) (ec70422_1298_1_725 ec70422_1298_1_408 ec70422_1298_1_239 (nat_lit 406) (ec70422_1298_1_704 ec70422_1298_1_25 ec70422_1298_1_408 ec70422_1298_1_286 ec70422_1298_1_938)) ec70422_1298_1_298.2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1298_1_459 ec70422_1298_1_217 Bool.true (nat_lit 1138) (ec70422_1298_1_470 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1298_1_459) ec70422_1298_1_871 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

omit [Fintype I] in
theorem ec70422_1298_1_1318 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_914 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_928 ec70422_1298_1_914) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_928 ec70422_1298_1_914 Bool.true Bool.true (ec70422_1298_1_1308 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1319 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 6399)) ec70422_1298_1_929) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1041 n ec70422_1298_1_929 Bool.true (nat_lit 6399) (ec70422_1298_1_1317 n)

omit [Fintype I] in
theorem ec70422_1298_1_1320 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_359 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_14) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_14 (ec70422_1298_1_359 n) ec70422_1298_1_230 (ec70422_1298_1_1309 n)

omit [Fintype I] in
theorem ec70422_1298_1_1321 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n) ec70422_1298_1_14 ec70422_1298_1_230 :=
  fun (n : Real) ↦ ec70422_1298_1_1074 n ec70422_1298_1_14 (ec70422_1298_1_359 n) ec70422_1298_1_230 (ec70422_1298_1_1309 n)

omit [Fintype I] in
theorem ec70422_1298_1_1322 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_359 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_14) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_14 (ec70422_1298_1_359 n) ec70422_1298_1_230 (ec70422_1298_1_1309 n)

omit [Fintype I] in
theorem ec70422_1298_1_1323 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_37) ec70422_1298_1_647 → @Eq.{1} Real ec70422_1298_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_630 ec70422_1298_1_647) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n ec70422_1298_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_37) ec70422_1298_1_630 ec70422_1298_1_647 (ec70422_1298_1_1311 n)

omit [Fintype I] in
theorem ec70422_1298_1_1324 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) (Nat.add ec70422_1298_1_777 ec70422_1298_1_794) :=
  fun (n : Real) ↦ ec70422_1298_1_1234 n (ec70422_1298_1_1203 n)

omit [Fintype I] in
theorem ec70422_1298_1_1326 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_992 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_932 ec70422_1298_1_992) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_932 ec70422_1298_1_992 Bool.true Bool.false (ec70422_1298_1_1319 n)

omit [Fintype I] in
theorem ec70422_1298_1_1328 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) ec70422_1298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1759159314023200)) (ec70422_1298_1_1321 n)

omit [Fintype I] in
theorem ec70422_1298_1_1329 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_35 ec70422_1298_1_628 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_359 n) ec70422_1298_1_35) (Nat.add ec70422_1298_1_614 ec70422_1298_1_628) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_359 n) ec70422_1298_1_35 ec70422_1298_1_614 ec70422_1298_1_628 (ec70422_1298_1_1320 n)

omit [Fintype I] in
theorem ec70422_1298_1_1330 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_302 n) ec70422_1298_1_737 → @LE.le.{0} Real Real.instLE (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_615 ec70422_1298_1_737) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1083 n (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) ec70422_1298_1_615 ec70422_1298_1_737 (ec70422_1298_1_1322 n)

omit [Fintype I] in
theorem ec70422_1298_1_1331 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_885 ec70422_1298_1_872) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1231 n (ec70422_1298_1_1226 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1332 :
    ∀ (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759159314023200) ec70422_1298_1_572 (Nat.add (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec70422_1298_1_817) ec70422_1298_1_747)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) s → @LE.le.{0} Real Real.instLE (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) :=
  fun (n : Real) ↦ ec70422_1298_1_1292 n (ec70422_1298_1_1081 n (ec70422_1298_1_736 n) ec70422_1298_1_817 (nat_lit 2) (ec70422_1298_1_1072 n ec70422_1298_1_550 (ec70422_1298_1_736 n) (ec70422_1298_1_1061 n) (ec70422_1298_1_1095 n)))

omit [Fintype I] in
theorem ec70422_1298_1_1333 :
    ∀ (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759159314023200) ec70422_1298_1_572 (Nat.add (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) (Nat.mul (Nat.succ (nat_lit 6553599)) (Nat.add (Nat.mul (nat_lit 2) ec70422_1298_1_817) ec70422_1298_1_747)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) s → @LE.le.{0} Real Real.instLE (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) :=
  fun (n : Real) ↦ ec70422_1298_1_1332 n (nat_lit 6553599)

omit [Fintype I] in
theorem ec70422_1298_1_1334 :
    ∀ (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) s → @LE.le.{0} Real Real.instLE (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) :=
  fun (n : Real) ↦ ec70422_1298_1_1333 n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1298_1_1335 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) Bool.true → @LE.le.{0} Real Real.instLE (ec70422_1298_1_388 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_736 n)) :=
  fun (n : Real) ↦ ec70422_1298_1_1334 n Bool.true

omit [Fintype I] in
theorem ec70422_1298_1_1336 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1298_1_69) (Nat.mul (nat_lit 1048576) ec70422_1298_1_593) :=
  fun (n : Real) ↦ ec70422_1298_1_1085 n (nat_lit 1048576) (ec70422_1298_1_1328 n)

omit [Fintype I] in
theorem ec70422_1298_1_1339 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_740 n) (ec70422_1298_1_742 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_807 ec70422_1298_1_934) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1198 n (ec70422_1298_1_1249 n)

omit [Fintype I] in
theorem ec70422_1298_1_1343 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_882 ec70422_1298_1_945) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1209 n (ec70422_1298_1_1250 n)

omit [Fintype I] in
theorem ec70422_1298_1_1344 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_966 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_990 ec70422_1298_1_966) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1047 n ec70422_1298_1_990 ec70422_1298_1_966 Bool.false Bool.false (ec70422_1298_1_1343 n)

omit [Fintype I] in
theorem ec70422_1298_1_1348 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_577 ec70422_1298_1_822) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1298_1_1186 n (ec70422_1298_1_1286 n)

omit [Fintype I] in
theorem ec70422_1298_1_1349 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_874 ec70422_1298_1_831) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1239 n (ec70422_1298_1_1259 n)

omit [Fintype I] in
theorem ec70422_1298_1_1350 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_649 ec70422_1298_1_818) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1316 n (ec70422_1298_1_1115 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1352 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.mul (Nat.succ (nat_lit 12799)) ec70422_1298_1_918) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1041 n ec70422_1298_1_918 Bool.false (nat_lit 12799) (ec70422_1298_1_1350 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1353 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_920 ec70422_1298_1_924) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_920 ec70422_1298_1_924 Bool.false Bool.false (ec70422_1298_1_1352 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1354 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_830 ec70422_1298_1_954) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1284 n hn (ec70422_1298_1_1240 n)

omit [Fintype I] in
theorem ec70422_1298_1_1357 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_1016 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_986 ec70422_1298_1_1016) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_986 ec70422_1298_1_1016 Bool.false Bool.true (ec70422_1298_1_1354 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1358 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_740 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_375 n) (ec70422_1298_1_546 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_809 ec70422_1298_1_923) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1164 n (ec70422_1298_1_1324 n)

omit [Fintype I] in
theorem ec70422_1298_1_1368 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (ec70422_1298_1_404 n) (ec70422_1298_1_895 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_772 ec70422_1298_1_672) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1251 n (ec70422_1298_1_1294 n)

omit [Fintype I] in
theorem ec70422_1298_1_1378 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_359 n) (ec70422_1298_1_302 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_615 ec70422_1298_1_737) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1330 n (ec70422_1298_1_1283 n)

omit [Fintype I] in
theorem ec70422_1298_1_1380 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) (Nat.add ec70422_1298_1_747 ec70422_1298_1_609) :=
  fun (n : Real) ↦ ec70422_1298_1_1277 n (ec70422_1298_1_1336 n)

omit [Fintype I] in
theorem ec70422_1298_1_1381 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_37 ec70422_1298_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_639 ec70422_1298_1_646) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1313 n (ec70422_1298_1_1298 n)

omit [Fintype I] in
theorem ec70422_1298_1_1382 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_639 ec70422_1298_1_646) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1381 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit [Fintype I] in
theorem ec70422_1298_1_1383 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_615 ec70422_1298_1_737) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1378 n (ec70422_1298_1_1093 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1384 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 26214399)) ec70422_1298_1_864) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_864 Bool.false (nat_lit 26214399) (ec70422_1298_1_1382 n)

omit [Fintype I] in
theorem ec70422_1298_1_1385 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) (Nat.add ec70422_1298_1_706 ec70422_1298_1_609) :=
  fun (n : Real) ↦ ec70422_1298_1_1291 n (ec70422_1298_1_1336 n)

omit [Fintype I] in
theorem ec70422_1298_1_1386 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_868) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_868 Bool.false (nat_lit 13107199) (ec70422_1298_1_1383 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1387 :
    ∀ (n : Real), @Eq.{1} Real ec70422_1298_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1298_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_630 ec70422_1298_1_647) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1323 n (ec70422_1298_1_1312 n)

omit [Fintype I] in
theorem ec70422_1298_1_1388 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_630 ec70422_1298_1_647) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1387 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit [Fintype I] in
theorem ec70422_1298_1_1389 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_880 ec70422_1298_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_880 ec70422_1298_1_1021 Bool.false Bool.false (ec70422_1298_1_1386 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1390 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_359 n) ec70422_1298_1_35) (Nat.add ec70422_1298_1_614 ec70422_1298_1_628) :=
  fun (n : Real) ↦ ec70422_1298_1_1329 n (ec70422_1298_1_1310 n)

omit [Fintype I] in
theorem ec70422_1298_1_1391 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_860) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_860 Bool.false (nat_lit 13107199) (ec70422_1298_1_1388 n)

omit [Fintype I] in
theorem ec70422_1298_1_1394 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_873 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_865 ec70422_1298_1_873) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_865 ec70422_1298_1_873 Bool.false Bool.false (ec70422_1298_1_1391 n)

omit [Fintype I] in
theorem ec70422_1298_1_1397 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_489 n) (ec70422_1298_1_373 n ec70422_1298_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_820 ec70422_1298_1_853) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_489 n) (ec70422_1298_1_373 n ec70422_1298_1_35) ec70422_1298_1_820 ec70422_1298_1_853 (ec70422_1298_1_1072 n ec70422_1298_1_556 (ec70422_1298_1_489 n) (ec70422_1298_1_1067 n) (ec70422_1298_1_1075 n)) (ec70422_1298_1_1390 n)

omit [Fintype I] in
theorem ec70422_1298_1_1398 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_990 ec70422_1298_1_966) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1344 n (ec70422_1298_1_1331 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1400 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_970 ec70422_1298_1_957) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1315 n (ec70422_1298_1_1349 n)

omit [Fintype I] in
theorem ec70422_1298_1_1401 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_928 ec70422_1298_1_914) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1318 n hn (ec70422_1298_1_1348 n)

omit [Fintype I] in
theorem ec70422_1298_1_1402 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_820 ec70422_1298_1_853) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1397 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec70422_1298_1_477 n) (ec70422_1298_1_323 n) Bool.false (nat_lit 4) (nat_lit 1) (ec70422_1298_1_496 n) (@Eq.refl.{1} Bool Bool.true)).1 (ec70422_1298_1_1092 n hn))

omit [Fintype I] in
theorem ec70422_1298_1_1404 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_1053 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_1025 ec70422_1298_1_1053) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_1025 ec70422_1298_1_1053 Bool.false Bool.true (ec70422_1298_1_1398 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1406 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_1015 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_991 ec70422_1298_1_1015) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_991 ec70422_1298_1_1015 Bool.true Bool.false (ec70422_1298_1_1401 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1407 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_952) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_952 Bool.false (nat_lit 13107199) (ec70422_1298_1_1402 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1409 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_375 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_347 n) ec70422_1298_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_797 ec70422_1298_1_862) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1241 n (ec70422_1298_1_1385 n)

omit [Fintype I] in
theorem ec70422_1298_1_1410 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_797 ec70422_1298_1_862) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1409 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1298_1_347 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1298_1_279 n)).1)

omit [Fintype I] in
theorem ec70422_1298_1_1412 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 199)) ec70422_1298_1_948) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_948 Bool.true (nat_lit 199) (ec70422_1298_1_1410 n)

omit [Fintype I] in
theorem ec70422_1298_1_1414 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1298_1_402 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_388 n) ec70422_1298_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_759 ec70422_1298_1_876) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1276 n (ec70422_1298_1_1380 n)

omit [Fintype I] in
theorem ec70422_1298_1_1415 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_759 ec70422_1298_1_876) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1414 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1298_1_388 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1298_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)

omit [Fintype I] in
theorem ec70422_1298_1_1417 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 24)) ec70422_1298_1_946) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_946 Bool.true (nat_lit 24) (ec70422_1298_1_1415 n)

omit [Fintype I] in
theorem ec70422_1298_1_1418 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_951 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_947 ec70422_1298_1_951) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_947 ec70422_1298_1_951 Bool.true Bool.true (ec70422_1298_1_1417 n)

omit [Fintype I] in
theorem ec70422_1298_1_1424 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_865 ec70422_1298_1_873) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1394 n (ec70422_1298_1_1384 n)

omit [Fintype I] in
theorem ec70422_1298_1_1425 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1024 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_964 ec70422_1298_1_1024) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_964 ec70422_1298_1_1024 Bool.false Bool.true (ec70422_1298_1_1424 n)

omit [Fintype I] in
theorem ec70422_1298_1_1426 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_991 ec70422_1298_1_1015) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1406 n hn (ec70422_1298_1_1400 n)

omit [Fintype I] in
theorem ec70422_1298_1_1427 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) ec70422_1298_1_1068 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1039 n) (Nat.add ec70422_1298_1_1052 ec70422_1298_1_1068) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1047 n ec70422_1298_1_1052 ec70422_1298_1_1068 Bool.true Bool.true (ec70422_1298_1_1426 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1430 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_947 ec70422_1298_1_951) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec70422_1298_1_1418 n (ec70422_1298_1_1412 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1646_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1646_1_32

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_38 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_38 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec70422_1646_1_1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70422_1646_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70422_1646_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_100 :
    Nat :=
  ec70422_1646_1_95 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_107 :
    Nat :=
  Nat.add ec70422_1646_1_65 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) ec70422_1646_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1646_1_70

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_115 :
    Nat :=
  ec70422_1646_1_92 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_118 :
    Nat :=
  ec70422_1646_1_83 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1646_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_126 :
    Nat :=
  ec70422_1646_1_82 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1646_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_108

omit [Fintype I] in
theorem ec70422_1646_1_154 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8788) ec70422_1646_1_116 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_156 :
    Nat :=
  ec70422_1646_1_82 ec70422_1646_1_32

omit [Fintype I] in
theorem ec70422_1646_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_162 :
    Nat :=
  ec70422_1646_1_92 ec70422_1646_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_163 :
    Nat :=
  ec70422_1646_1_144 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_165 :
    Nat :=
  ec70422_1646_1_134 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_166 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_1646_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_169 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_170 :
    Nat :=
  ec70422_1646_1_132 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_174 :
    Nat :=
  ec70422_1646_1_83 ec70422_1646_1_37

omit [Fintype I] in
theorem ec70422_1646_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_177 :
    Nat :=
  ec70422_1646_1_142 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 s ec70422_1646_1_116 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_182 :
    Nat :=
  ec70422_1646_1_149 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_184 :
    Nat :=
  ec70422_1646_1_135 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_187 :
    Nat :=
  ec70422_1646_1_151 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_121

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_194 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1646_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_196 :
    Nat :=
  ec70422_1646_1_147 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_189

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_189

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_207 :
    Nat :=
  ec70422_1646_1_135 ec70422_1646_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_210 :
    Nat :=
  ec70422_1646_1_132 ec70422_1646_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_218 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1646_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_220 :
    Nat :=
  ec70422_1646_1_200 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_226 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_170

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_227 :
    Nat :=
  ec70422_1646_1_134 ec70422_1646_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_231 :
    Nat :=
  ec70422_1646_1_149 ec70422_1646_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_233 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_174

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_236 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1646_1_196

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_237 :
    Nat :=
  ec70422_1646_1_199 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_241 :
    Nat :=
  ec70422_1646_1_144 ec70422_1646_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_245 :
    Nat :=
  ec70422_1646_1_151 ec70422_1646_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_247 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_248 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_249 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1646_1_177

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_251 :
    Nat :=
  ec70422_1646_1_147 ec70422_1646_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_252 :
    Nat :=
  ec70422_1646_1_142 ec70422_1646_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_259 :
    Nat :=
  ec70422_1646_1_10 ec70422_1646_1_169

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_268 :
    Nat :=
  ec70422_1646_1_151 ec70422_1646_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_269 :
    Nat :=
  ec70422_1646_1_134 ec70422_1646_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_270 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_272 :
    Nat :=
  ec70422_1646_1_135 ec70422_1646_1_70

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_274 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_277 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1646_1_241

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_281 :
    Nat :=
  ec70422_1646_1_132 ec70422_1646_1_70

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_286 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70422_1646_1_220

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_287 :
    Nat :=
  ec70422_1646_1_199 ec70422_1646_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_288 :
    Nat :=
  ec70422_1646_1_144 ec70422_1646_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_291 :
    Nat :=
  ec70422_1646_1_147 ec70422_1646_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_296 :
    Nat :=
  ec70422_1646_1_149 ec70422_1646_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_297 :
    Nat :=
  ec70422_1646_1_142 ec70422_1646_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_300 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_220

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_301 :
    Nat :=
  ec70422_1646_1_200 ec70422_1646_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_303 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1646_1_251

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_306 :
    Nat :=
  ec70422_1646_1_199 ec70422_1646_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_307 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1646_1_297

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_314 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1646_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_319 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_268

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_320 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1646_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_321 :
    Nat :=
  ec70422_1646_1_200 ec70422_1646_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_327 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_306

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_328 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_329 :
    Nat :=
  ec70422_1646_1_200 ec70422_1646_1_121

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_335 :
    Nat :=
  ec70422_1646_1_199 ec70422_1646_1_121

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_349 :
    Nat :=
  Nat.mul (nat_lit 12800) ec70422_1646_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_355 :
    Nat :=
  Nat.add ec70422_1646_1_194 ec70422_1646_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_416 :
    Nat :=
  Nat.add ec70422_1646_1_291 ec70422_1646_1_252

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_418 :
    Nat :=
  Nat.add ec70422_1646_1_226 ec70422_1646_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_424 :
    Nat :=
  Nat.add ec70422_1646_1_248 ec70422_1646_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_425 :
    Nat :=
  Nat.add ec70422_1646_1_210 ec70422_1646_1_272

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_435 :
    Nat :=
  Nat.add ec70422_1646_1_236 ec70422_1646_1_307

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_438 :
    Nat :=
  Nat.add ec70422_1646_1_319 ec70422_1646_1_227

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_443 :
    Nat :=
  Nat.add ec70422_1646_1_218 ec70422_1646_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_447 :
    Nat :=
  ec70422_1646_1_31 ec70422_1646_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_449 :
    Nat :=
  ec70422_1646_1_40 ec70422_1646_1_424

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_454 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_425

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_463 :
    Nat :=
  Nat.add ec70422_1646_1_277 ec70422_1646_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_471 :
    Nat :=
  ec70422_1646_1_31 ec70422_1646_1_438

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_473 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec70422_1646_1_443

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_483 :
    Nat :=
  Nat.add ec70422_1646_1_300 ec70422_1646_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_498 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_513 :
    Nat :=
  Nat.add ec70422_1646_1_286 ec70422_1646_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_528 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec70422_1646_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_540 :
    Nat :=
  Nat.add ec70422_1646_1_328 ec70422_1646_1_329

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_560 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_513

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70422_1646_1_157 ec70422_1646_1_466

omit [Fintype I] in
theorem ec70422_1646_1_630 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535

omit [Fintype I] in
theorem ec70422_1646_1_633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 ec70422_1646_1_61 ec70422_1646_1_535 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543

omit [Fintype I] in
theorem ec70422_1646_1_635 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535

omit [Fintype I] in
theorem ec70422_1646_1_651 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577

omit [Fintype I] in
theorem ec70422_1646_1_654 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 ec70422_1646_1_74 ec70422_1646_1_577 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_655 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579

omit [Fintype I] in
theorem ec70422_1646_1_659 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577

omit [Fintype I] in
theorem ec70422_1646_1_669 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_655 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_655

omit [Fintype I] in
theorem ec70422_1646_1_670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_655

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_699 :
    Nat :=
  Nat.add ec70422_1646_1_540 ec70422_1646_1_287

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_728 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec70422_1646_1_699

omit [Fintype I] in
theorem ec70422_1646_1_753 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) ec70422_1646_1_108 (ec70422_1646_1_675 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)

omit [Fintype I] in
theorem ec70422_1646_1_755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 ec70422_1646_1_189 ec70422_1646_1_652 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_757 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_761 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)

omit [Fintype I] in
theorem ec70422_1646_1_766 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_761 n)

omit [Fintype I] in
theorem ec70422_1646_1_767 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) ec70422_1646_1_116 (ec70422_1646_1_689 n) :=
  fun (n : Real) ↦ ec70422_1646_1_181 (ec70422_1646_1_689 n)

omit [Fintype I] in
theorem ec70422_1646_1_769 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_761 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_761 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_761 n)

omit [Fintype I] in
theorem ec70422_1646_1_770 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_757

omit [Fintype I] in
theorem ec70422_1646_1_771 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_761 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_761 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_761 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_774 :
    Nat :=
  Nat.add ec70422_1646_1_435 ec70422_1646_1_447

omit [Fintype I] in
theorem ec70422_1646_1_775 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_757

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_776 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1646_1_173 (ec70422_1646_1_689 n)

omit [Fintype I] in
theorem ec70422_1646_1_777 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_757

omit [Fintype I] in
theorem ec70422_1646_1_779 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_757

omit [Fintype I] in
theorem ec70422_1646_1_780 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_757 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_757

omit [Fintype I] in
theorem ec70422_1646_1_788 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_776 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_776 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_776 n)

omit [Fintype I] in
theorem ec70422_1646_1_791 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 ec70422_1646_1_127 ec70422_1646_1_693 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693

omit [Fintype I] in
theorem ec70422_1646_1_802 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_776 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_776 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_776 n)

omit [Fintype I] in
theorem ec70422_1646_1_867 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) ec70422_1646_1_220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70422_1646_1_89)) (Nat.mul n ec70422_1646_1_220) :=
  ec70422_1646_1_779 ec70422_1646_1_89 ec70422_1646_1_220

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_912 :
    Nat :=
  Nat.add ec70422_1646_1_560 ec70422_1646_1_728

omit [Fintype I] in
theorem ec70422_1646_1_1014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 ec70422_1646_1_32 ec70422_1646_1_254 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 ec70422_1646_1_32 ec70422_1646_1_346 ec70422_1646_1_254 ec70422_1646_1_633

omit [Fintype I] in
theorem ec70422_1646_1_1023 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 ec70422_1646_1_37 ec70422_1646_1_253 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 ec70422_1646_1_37 ec70422_1646_1_388 ec70422_1646_1_253 ec70422_1646_1_654

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


