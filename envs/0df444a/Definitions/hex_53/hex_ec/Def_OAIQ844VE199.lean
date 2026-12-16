-- Prove2me | Definitions.hex_53.hex_ec.Def_OAIQ844VE199
-- name    : OAIQ844VE199
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:29:29.258867+00:00
-- url     : https://prove2.me/theorems/53ecdb46-a5a7-541a-83d3-e904e83e95db
-- title:
--   Definitions bundle OAIQ844VE199 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 818 declarations of OpenAI's Lean: 538 definitions and 280 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_284`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_312`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_317`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_324`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_333`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_340`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_345`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_356`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_359`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_362` and 498 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE173`, `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE178`, `OAIQ844VE179` and `OAIQ844VE181` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE212` and `OAIQ844VE213`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_64.hex_e6.Def_OAIQ844VE175
import Definitions.hex_ab.hex_b4.Def_OAIQ844VE176
import Definitions.hex_c3.hex_3b.Def_OAIQ844VE178
import Definitions.hex_9a.hex_1d.Def_OAIQ844VE179
import Definitions.hex_30.hex_1b.Def_OAIQ844VE181

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

theorem ec56481_1645_1_27 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec56481_1645_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_55

@[reducible] noncomputable def ec56481_1645_1_67 :
    Nat :=
  ec56481_1645_1_66 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_84 :
    Nat :=
  ec56481_1645_1_66 ec56481_1645_1_7

@[reducible] noncomputable def ec56481_1645_1_95 :
    Nat :=
  Nat.mul (nat_lit 2) ec56481_1645_1_67

theorem ec56481_1645_1_162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_144 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_144 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_144 g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_144 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_144 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_144 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_144 g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_144 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_144 g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_144 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_144 g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_144 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_144 g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_27 g (ec56481_1645_1_144 g)

theorem ec56481_1645_1_164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec56481_1645_1_32 ℓ) (ec56481_1645_1_141 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_32 ℓ) (ec56481_1645_1_141 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec56481_1645_1_32 ℓ) (ec56481_1645_1_141 g)

theorem ec56481_1645_1_198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (b : Real), (@LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) b → False) → @LT.lt.{0} Real Real.instLT b (ec56481_1645_1_187 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec56481_1645_1_187 g ℓ)

theorem ec56481_1645_1_227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_187 g ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_187 g ℓ) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_187 g ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_187 g ℓ))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ (ec56481_1645_1_27 g (ec56481_1645_1_187 g ℓ)).2.2.2.2.2

@[reducible] noncomputable def ec56481_1645_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225

@[reducible] noncomputable def ec56481_1645_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225

@[reducible] noncomputable def ec56481_1645_1_232 :
    Nat :=
  ec56481_1645_1_229 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_234 :
    Nat :=
  ec56481_1645_1_228 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_242 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1645_1_234

@[reducible] noncomputable def ec56481_1645_1_243 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_1645_1_234

@[reducible] noncomputable def ec56481_1645_1_246 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1645_1_232

@[reducible] noncomputable def ec56481_1645_1_249 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_5

@[reducible] noncomputable def ec56481_1645_1_251 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_5

@[reducible] noncomputable def ec56481_1645_1_252 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec56481_1645_1_234

@[reducible] noncomputable def ec56481_1645_1_258 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_33

@[reducible] noncomputable def ec56481_1645_1_261 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_33

@[reducible] noncomputable def ec56481_1645_1_271 :
    Nat :=
  ec56481_1645_1_17 ec56481_1645_1_242

theorem ec56481_1645_1_277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec56481_1645_1_233 g)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec56481_1645_1_233 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec56481_1645_1_233 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_46 (ec56481_1645_1_233 g)

@[reducible] noncomputable def ec56481_1645_1_279 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_60

@[reducible] noncomputable def ec56481_1645_1_284 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_60

@[reducible] noncomputable def ec56481_1645_1_291 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_1645_1_284

@[reducible] noncomputable def ec56481_1645_1_292 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_76

@[reducible] noncomputable def ec56481_1645_1_295 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_76

@[reducible] noncomputable def ec56481_1645_1_298 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_1645_1_279

@[reducible] noncomputable def ec56481_1645_1_306 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_87

@[reducible] noncomputable def ec56481_1645_1_307 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_87

@[reducible] noncomputable def ec56481_1645_1_312 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_109

@[reducible] noncomputable def ec56481_1645_1_317 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_109

@[reducible] noncomputable def ec56481_1645_1_319 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_117

@[reducible] noncomputable def ec56481_1645_1_324 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_117

@[reducible] noncomputable def ec56481_1645_1_328 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_118

@[reducible] noncomputable def ec56481_1645_1_332 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_118

@[reducible] noncomputable def ec56481_1645_1_333 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_127

@[reducible] noncomputable def ec56481_1645_1_334 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_127

@[reducible] noncomputable def ec56481_1645_1_340 :
    Nat :=
  Nat.mul (nat_lit 390) ec56481_1645_1_332

@[reducible] noncomputable def ec56481_1645_1_344 :
    Nat :=
  Nat.mul (nat_lit 100000) ec56481_1645_1_328

@[reducible] noncomputable def ec56481_1645_1_345 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_140

@[reducible] noncomputable def ec56481_1645_1_347 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_140

@[reducible] noncomputable def ec56481_1645_1_355 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_148

@[reducible] noncomputable def ec56481_1645_1_356 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_148

@[reducible] noncomputable def ec56481_1645_1_359 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_161

@[reducible] noncomputable def ec56481_1645_1_362 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_161

@[reducible] noncomputable def ec56481_1645_1_365 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_163

@[reducible] noncomputable def ec56481_1645_1_367 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_163

@[reducible] noncomputable def ec56481_1645_1_370 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_171

@[reducible] noncomputable def ec56481_1645_1_372 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_173

@[reducible] noncomputable def ec56481_1645_1_374 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_173

@[reducible] noncomputable def ec56481_1645_1_376 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_188

@[reducible] noncomputable def ec56481_1645_1_377 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_188

@[reducible] noncomputable def ec56481_1645_1_379 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_200

@[reducible] noncomputable def ec56481_1645_1_380 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1645_1_376

@[reducible] noncomputable def ec56481_1645_1_387 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_200

@[reducible] noncomputable def ec56481_1645_1_388 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1645_1_387

@[reducible] noncomputable def ec56481_1645_1_389 :
    Nat :=
  ec56481_1645_1_228 ec56481_1645_1_215

@[reducible] noncomputable def ec56481_1645_1_392 :
    Nat :=
  ec56481_1645_1_229 ec56481_1645_1_215

theorem ec56481_1645_1_412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)

theorem ec56481_1645_1_414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)

theorem ec56481_1645_1_415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)

theorem ec56481_1645_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)

theorem ec56481_1645_1_417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_413 g ℓ)

theorem ec56481_1645_1_418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_413 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_413 g ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_413 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_422 :
    Nat :=
  Nat.add ec56481_1645_1_298 ec56481_1645_1_243

@[reducible] noncomputable def ec56481_1645_1_423 :
    Nat :=
  Nat.add ec56481_1645_1_246 ec56481_1645_1_306

@[reducible] noncomputable def ec56481_1645_1_425 :
    Nat :=
  ec56481_1645_1_6 ec56481_1645_1_422

@[reducible] noncomputable def ec56481_1645_1_428 :
    Nat :=
  ec56481_1645_1_10 ec56481_1645_1_423

@[reducible] noncomputable def ec56481_1645_1_431 :
    Nat :=
  Nat.add ec56481_1645_1_324 ec56481_1645_1_252

@[reducible] noncomputable def ec56481_1645_1_436 :
    Nat :=
  Nat.add ec56481_1645_1_295 ec56481_1645_1_317

@[reducible] noncomputable def ec56481_1645_1_438 :
    Nat :=
  Nat.add ec56481_1645_1_340 ec56481_1645_1_251

@[reducible] noncomputable def ec56481_1645_1_441 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_438

@[reducible] noncomputable def ec56481_1645_1_446 :
    Nat :=
  Nat.add ec56481_1645_1_307 ec56481_1645_1_324

@[reducible] noncomputable def ec56481_1645_1_451 :
    Nat :=
  Nat.add ec56481_1645_1_362 ec56481_1645_1_252

@[reducible] noncomputable def ec56481_1645_1_452 :
    Nat :=
  ec56481_1645_1_10 ec56481_1645_1_446

@[reducible] noncomputable def ec56481_1645_1_459 :
    Nat :=
  Nat.add ec56481_1645_1_312 ec56481_1645_1_334

@[reducible] noncomputable def ec56481_1645_1_460 :
    Nat :=
  Nat.add ec56481_1645_1_319 ec56481_1645_1_332

@[reducible] noncomputable def ec56481_1645_1_462 :
    Nat :=
  Nat.add ec56481_1645_1_249 ec56481_1645_1_374

@[reducible] noncomputable def ec56481_1645_1_463 :
    Nat :=
  ec56481_1645_1_2 ec56481_1645_1_460

@[reducible] noncomputable def ec56481_1645_1_464 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_459

@[reducible] noncomputable def ec56481_1645_1_469 :
    Nat :=
  Nat.add ec56481_1645_1_292 ec56481_1645_1_367

@[reducible] noncomputable def ec56481_1645_1_471 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_462

@[reducible] noncomputable def ec56481_1645_1_472 :
    Nat :=
  Nat.add ec56481_1645_1_377 ec56481_1645_1_258

@[reducible] noncomputable def ec56481_1645_1_477 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_469

@[reducible] noncomputable def ec56481_1645_1_482 :
    Nat :=
  Nat.add ec56481_1645_1_356 ec56481_1645_1_333

@[reducible] noncomputable def ec56481_1645_1_486 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_482

@[reducible] noncomputable def ec56481_1645_1_488 :
    Nat :=
  Nat.add ec56481_1645_1_359 ec56481_1645_1_355

@[reducible] noncomputable def ec56481_1645_1_491 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_488

@[reducible] noncomputable def ec56481_1645_1_493 :
    Nat :=
  Nat.add ec56481_1645_1_344 ec56481_1645_1_389

@[reducible] noncomputable def ec56481_1645_1_494 :
    Nat :=
  Nat.add ec56481_1645_1_372 ec56481_1645_1_365

@[reducible] noncomputable def ec56481_1645_1_497 :
    Nat :=
  ec56481_1645_1_15 ec56481_1645_1_493

@[reducible] noncomputable def ec56481_1645_1_508 :
    Nat :=
  Nat.add ec56481_1645_1_261 ec56481_1645_1_436

@[reducible] noncomputable def ec56481_1645_1_509 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_508

@[reducible] noncomputable def ec56481_1645_1_512 :
    Nat :=
  Nat.add ec56481_1645_1_392 ec56481_1645_1_379

@[reducible] noncomputable def ec56481_1645_1_517 :
    Nat :=
  ec56481_1645_1_15 ec56481_1645_1_512

theorem ec56481_1645_1_523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_68 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)

theorem ec56481_1645_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)

theorem ec56481_1645_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)

theorem ec56481_1645_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_68 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)

theorem ec56481_1645_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_525 g ℓ)

theorem ec56481_1645_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1645_1_525 g ℓ)

theorem ec56481_1645_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_525 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_525 g ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_525 g ℓ)

theorem ec56481_1645_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_525 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_525 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_525 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_538 :
    Nat :=
  Nat.add ec56481_1645_1_380 ec56481_1645_1_431

@[reducible] noncomputable def ec56481_1645_1_539 :
    Nat :=
  ec56481_1645_1_13 ec56481_1645_1_538

@[reducible] noncomputable def ec56481_1645_1_541 :
    Nat :=
  Nat.add ec56481_1645_1_345 ec56481_1645_1_472

@[reducible] noncomputable def ec56481_1645_1_544 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_541

@[reducible] noncomputable def ec56481_1645_1_545 :
    Nat :=
  Nat.add ec56481_1645_1_388 ec56481_1645_1_451

@[reducible] noncomputable def ec56481_1645_1_546 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_545

@[reducible] noncomputable def ec56481_1645_1_553 :
    Nat :=
  Nat.add ec56481_1645_1_425 ec56481_1645_1_452

@[reducible] noncomputable def ec56481_1645_1_555 :
    Nat :=
  Nat.add ec56481_1645_1_494 ec56481_1645_1_370

@[reducible] noncomputable def ec56481_1645_1_558 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_555

@[reducible] noncomputable def ec56481_1645_1_560 :
    Nat :=
  Nat.add ec56481_1645_1_463 ec56481_1645_1_428

@[reducible] noncomputable def ec56481_1645_1_564 :
    Nat :=
  Nat.add ec56481_1645_1_539 ec56481_1645_1_271

@[reducible] noncomputable def ec56481_1645_1_571 :
    Nat :=
  Nat.add ec56481_1645_1_464 ec56481_1645_1_486

@[reducible] noncomputable def ec56481_1645_1_573 :
    Nat :=
  Nat.add ec56481_1645_1_497 ec56481_1645_1_441

theorem ec56481_1645_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) ec56481_1645_1_30 (ec56481_1645_1_361 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_416 g ℓ ec56481_1645_1_30 (ec56481_1645_1_44 ℓ) (ec56481_1645_1_361 g ℓ) (ec56481_1645_1_415 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_580 :
    Nat :=
  Nat.add ec56481_1645_1_517 ec56481_1645_1_471

@[reducible] noncomputable def ec56481_1645_1_583 :
    Nat :=
  Nat.add ec56481_1645_1_477 ec56481_1645_1_546

@[reducible] noncomputable def ec56481_1645_1_587 :
    Nat :=
  Nat.add ec56481_1645_1_509 ec56481_1645_1_544

theorem ec56481_1645_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) ec56481_1645_1_7 (ec56481_1645_1_165 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_416 g ℓ ec56481_1645_1_7 (ec56481_1645_1_187 g ℓ) (ec56481_1645_1_165 g) (ec56481_1645_1_574 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_596 :
    Nat :=
  Nat.add ec56481_1645_1_491 ec56481_1645_1_580

@[reducible] noncomputable def ec56481_1645_1_600 :
    Nat :=
  Nat.add ec56481_1645_1_564 ec56481_1645_1_553

theorem ec56481_1645_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) ec56481_1645_1_54 (ec56481_1645_1_439 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_526 g ℓ ec56481_1645_1_54 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_439 g ℓ) (ec56481_1645_1_524 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_607 :
    Nat :=
  Nat.add ec56481_1645_1_573 ec56481_1645_1_571

theorem ec56481_1645_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) (ec56481_1645_1_144 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_55 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_414 g ℓ (nat_lit 1) (ec56481_1645_1_144 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec56481_1645_1_594 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_612 :
    Nat :=
  Nat.add ec56481_1645_1_558 ec56481_1645_1_587

@[reducible] noncomputable def ec56481_1645_1_632 :
    Nat :=
  Nat.add ec56481_1645_1_560 ec56481_1645_1_596

theorem ec56481_1645_1_641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)) (ec56481_1645_1_233 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_68 ec56481_1645_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_523 g ℓ ec56481_1645_1_34 (ec56481_1645_1_233 g) (ec56481_1645_1_325 g ℓ) (ec56481_1645_1_606 g ℓ)

theorem ec56481_1645_1_642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) ec56481_1645_1_34 (ec56481_1645_1_325 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_526 g ℓ ec56481_1645_1_34 (ec56481_1645_1_233 g) (ec56481_1645_1_325 g ℓ) (ec56481_1645_1_606 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_647 :
    Nat :=
  Nat.add ec56481_1645_1_583 ec56481_1645_1_612

theorem ec56481_1645_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)

theorem ec56481_1645_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)

theorem ec56481_1645_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)

theorem ec56481_1645_1_652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_225 (ec56481_1645_1_645 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)

theorem ec56481_1645_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1645_1_650 g)

theorem ec56481_1645_1_654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1645_1_650 g)

theorem ec56481_1645_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_650 g)

theorem ec56481_1645_1_656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1645_1_650 g)

theorem ec56481_1645_1_657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1645_1_650 g)

theorem ec56481_1645_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1645_1_650 g)

theorem ec56481_1645_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_650 g)

theorem ec56481_1645_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1645_1_650 g)

theorem ec56481_1645_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_650 g)

theorem ec56481_1645_1_664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_41 ec56481_1645_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec56481_1645_1_41) (Nat.mul n ec56481_1645_1_234) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_653 g ec56481_1645_1_41 ec56481_1645_1_234

theorem ec56481_1645_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) ec56481_1645_1_3 (ec56481_1645_1_135 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_526 g ℓ ec56481_1645_1_3 (ec56481_1645_1_172 g) (ec56481_1645_1_135 g ℓ) (ec56481_1645_1_642 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_682 :
    Nat :=
  Nat.add ec56481_1645_1_600 ec56481_1645_1_632

@[reducible] noncomputable def ec56481_1645_1_684 :
    Nat :=
  Nat.add ec56481_1645_1_607 ec56481_1645_1_647

theorem ec56481_1645_1_690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_215 (ec56481_1645_1_644 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_215 (ec56481_1645_1_255 g) (ec56481_1645_1_644 g) (ec56481_1645_1_652 g)

theorem ec56481_1645_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_200 (ec56481_1645_1_639 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_200 (ec56481_1645_1_288 g) (ec56481_1645_1_639 g) (ec56481_1645_1_690 g)

theorem ec56481_1645_1_697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_188 (ec56481_1645_1_637 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_188 (ec56481_1645_1_22 g) (ec56481_1645_1_637 g) (ec56481_1645_1_694 g)

theorem ec56481_1645_1_701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_173 (ec56481_1645_1_615 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_173 (ec56481_1645_1_196 g) (ec56481_1645_1_615 g) (ec56481_1645_1_697 g)

theorem ec56481_1645_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_171 (ec56481_1645_1_608 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_171 (ec56481_1645_1_247 g) (ec56481_1645_1_608 g) (ec56481_1645_1_701 g)

theorem ec56481_1645_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_20 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_163) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_163 (ec56481_1645_1_20 g) (ec56481_1645_1_605 g) (ec56481_1645_1_705 g)

theorem ec56481_1645_1_716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_163 (ec56481_1645_1_605 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_163 (ec56481_1645_1_20 g) (ec56481_1645_1_605 g) (ec56481_1645_1_705 g)

theorem ec56481_1645_1_717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_20 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_163) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_163 (ec56481_1645_1_20 g) (ec56481_1645_1_605 g) (ec56481_1645_1_705 g)

theorem ec56481_1645_1_738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_270 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_161 (ec56481_1645_1_270 g) (ec56481_1645_1_595 g) (ec56481_1645_1_716 g)

theorem ec56481_1645_1_739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_161 (ec56481_1645_1_595 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_161 (ec56481_1645_1_270 g) (ec56481_1645_1_595 g) (ec56481_1645_1_716 g)

theorem ec56481_1645_1_740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_270 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_161 (ec56481_1645_1_270 g) (ec56481_1645_1_595 g) (ec56481_1645_1_716 g)

theorem ec56481_1645_1_748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_62 ec56481_1645_1_252 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_362 ec56481_1645_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_654 g (ec56481_1645_1_270 g) ec56481_1645_1_62 ec56481_1645_1_362 ec56481_1645_1_252 (ec56481_1645_1_738 g)

theorem ec56481_1645_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_294 g) ec56481_1645_1_355 → @Eq.{1} Real (ec56481_1645_1_294 g) (ec56481_1645_1_270 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_359 ec56481_1645_1_355) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g (ec56481_1645_1_270 g) (ec56481_1645_1_294 g) ec56481_1645_1_359 ec56481_1645_1_355 (ec56481_1645_1_740 g)

theorem ec56481_1645_1_758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_148 (ec56481_1645_1_586 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_148 (ec56481_1645_1_294 g) (ec56481_1645_1_586 g) (ec56481_1645_1_739 g)

theorem ec56481_1645_1_759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_294 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_148) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_148 (ec56481_1645_1_294 g) (ec56481_1645_1_586 g) (ec56481_1645_1_739 g)

theorem ec56481_1645_1_760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_294 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_148) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_148 (ec56481_1645_1_294 g) (ec56481_1645_1_586 g) (ec56481_1645_1_739 g)

theorem ec56481_1645_1_769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_98 g) ec56481_1645_1_333 → @LE.le.{0} Real Real.instLE (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_356 ec56481_1645_1_333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_658 g (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) ec56481_1645_1_356 ec56481_1645_1_333 (ec56481_1645_1_759 g)

theorem ec56481_1645_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_140 (ec56481_1645_1_581 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_140 (ec56481_1645_1_192 g) (ec56481_1645_1_581 g) (ec56481_1645_1_758 g)

theorem ec56481_1645_1_775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_192 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_140 (ec56481_1645_1_192 g) (ec56481_1645_1_581 g) (ec56481_1645_1_758 g)

theorem ec56481_1645_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_192 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_140 (ec56481_1645_1_192 g) (ec56481_1645_1_581 g) (ec56481_1645_1_758 g)

theorem ec56481_1645_1_783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_149 ec56481_1645_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_192 g) ec56481_1645_1_149) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_654 g (ec56481_1645_1_192 g) ec56481_1645_1_149 ec56481_1645_1_347 ec56481_1645_1_291 (ec56481_1645_1_775 g)

theorem ec56481_1645_1_785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_38 g (ec56481_1645_1_152 g)) ec56481_1645_1_472 → @Eq.{1} Real (ec56481_1645_1_192 g) (ec56481_1645_1_38 g (ec56481_1645_1_152 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_345 ec56481_1645_1_472) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_660 g (ec56481_1645_1_192 g) (ec56481_1645_1_38 g (ec56481_1645_1_152 g)) ec56481_1645_1_345 ec56481_1645_1_472 (ec56481_1645_1_776 g)

theorem ec56481_1645_1_786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_127 (ec56481_1645_1_568 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_127 (ec56481_1645_1_98 g) (ec56481_1645_1_568 g) (ec56481_1645_1_774 g)

theorem ec56481_1645_1_787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_98 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_127 (ec56481_1645_1_98 g) (ec56481_1645_1_568 g) (ec56481_1645_1_774 g)

theorem ec56481_1645_1_788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_98 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_127 (ec56481_1645_1_98 g) (ec56481_1645_1_568 g) (ec56481_1645_1_774 g)

theorem ec56481_1645_1_795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_118 (ec56481_1645_1_562 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_562 g) (ec56481_1645_1_786 g)

theorem ec56481_1645_1_796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_118) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_562 g) (ec56481_1645_1_786 g)

theorem ec56481_1645_1_797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_118) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_562 g) (ec56481_1645_1_786 g)

theorem ec56481_1645_1_806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 390) ec56481_1645_1_332) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_653 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_332 (nat_lit 390) (ec56481_1645_1_796 g)

theorem ec56481_1645_1_807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec56481_1645_1_328) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_661 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_328 (nat_lit 100000) (ec56481_1645_1_797 g)

theorem ec56481_1645_1_810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_117 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_551 g) (ec56481_1645_1_795 g)

theorem ec56481_1645_1_811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_117 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_551 g) (ec56481_1645_1_795 g)

theorem ec56481_1645_1_812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_117 (ec56481_1645_1_551 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_117 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_551 g) (ec56481_1645_1_795 g)

theorem ec56481_1645_1_819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_19 g))) ec56481_1645_1_340 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_1645_1_650 g) (ec56481_1645_1_19 g) ec56481_1645_1_340 (ec56481_1645_1_806 g)

theorem ec56481_1645_1_820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_255 g) ec56481_1645_1_389 → @Eq.{1} Real (ec56481_1645_1_255 g) (ec56481_1645_1_26 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_344 ec56481_1645_1_389) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g (ec56481_1645_1_26 g) (ec56481_1645_1_255 g) ec56481_1645_1_344 ec56481_1645_1_389 (ec56481_1645_1_807 g)

theorem ec56481_1645_1_821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_62 ec56481_1645_1_252 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_324 ec56481_1645_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_654 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62 ec56481_1645_1_324 ec56481_1645_1_252 (ec56481_1645_1_810 g)

theorem ec56481_1645_1_822 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_332 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_319 ec56481_1645_1_332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_658 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_319 ec56481_1645_1_332 (ec56481_1645_1_811 g)

theorem ec56481_1645_1_823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_109 (ec56481_1645_1_535 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_109 (ec56481_1645_1_115 g) (ec56481_1645_1_535 g) (ec56481_1645_1_812 g)

theorem ec56481_1645_1_824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_109) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_109 (ec56481_1645_1_115 g) (ec56481_1645_1_535 g) (ec56481_1645_1_812 g)

theorem ec56481_1645_1_825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_109) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_109 (ec56481_1645_1_115 g) (ec56481_1645_1_535 g) (ec56481_1645_1_812 g)

theorem ec56481_1645_1_826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_196 g) (ec56481_1645_1_20 g))) (Nat.add ec56481_1645_1_372 ec56481_1645_1_365) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_1645_1_650 g) (ec56481_1645_1_196 g) (ec56481_1645_1_20 g) ec56481_1645_1_372 ec56481_1645_1_365 (ec56481_1645_1_651 g ec56481_1645_1_173 (ec56481_1645_1_196 g) (ec56481_1645_1_615 g) (ec56481_1645_1_697 g)) (ec56481_1645_1_717 g)

theorem ec56481_1645_1_828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_175 g) ec56481_1645_1_251 → @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_340 ec56481_1645_1_251) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g (ec56481_1645_1_40 g) (ec56481_1645_1_175 g) ec56481_1645_1_340 ec56481_1645_1_251 (ec56481_1645_1_819 g)

theorem ec56481_1645_1_832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_103 g) ec56481_1645_1_334 → @Eq.{1} Real (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_312 ec56481_1645_1_334) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_660 g (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) ec56481_1645_1_312 ec56481_1645_1_334 (ec56481_1645_1_825 g)

theorem ec56481_1645_1_833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) ec56481_1645_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_87) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_87 ec56481_1645_1_214 (ec56481_1645_1_483 g) (ec56481_1645_1_823 g)

theorem ec56481_1645_1_834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_87) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_87 ec56481_1645_1_214 (ec56481_1645_1_483 g) (ec56481_1645_1_823 g)

theorem ec56481_1645_1_835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_87 (ec56481_1645_1_483 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_87 ec56481_1645_1_214 (ec56481_1645_1_483 g) (ec56481_1645_1_823 g)

theorem ec56481_1645_1_836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_247 g) ec56481_1645_1_370 → @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_494 ec56481_1645_1_370) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g (ec56481_1645_1_222 g) (ec56481_1645_1_247 g) ec56481_1645_1_494 ec56481_1645_1_370 (ec56481_1645_1_826 g)

theorem ec56481_1645_1_842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_23 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_76 (ec56481_1645_1_23 g) (ec56481_1645_1_448 g) (ec56481_1645_1_835 g)

theorem ec56481_1645_1_843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_76 (ec56481_1645_1_448 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_76 (ec56481_1645_1_23 g) (ec56481_1645_1_448 g) (ec56481_1645_1_835 g)

theorem ec56481_1645_1_844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_23 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_76 (ec56481_1645_1_23 g) (ec56481_1645_1_448 g) (ec56481_1645_1_835 g)

theorem ec56481_1645_1_845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_324 → @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_307 ec56481_1645_1_324) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_658 g ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_307 ec56481_1645_1_324 (ec56481_1645_1_834 g)

theorem ec56481_1645_1_846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_255 g) (ec56481_1645_1_26 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_344 ec56481_1645_1_389) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_820 g (ec56481_1645_1_649 g ec56481_1645_1_215 (ec56481_1645_1_255 g) (ec56481_1645_1_644 g) (ec56481_1645_1_652 g))

theorem ec56481_1645_1_852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_60 ec56481_1645_1_137 (ec56481_1645_1_394 g) (ec56481_1645_1_843 g)

theorem ec56481_1645_1_853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) ec56481_1645_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_60 ec56481_1645_1_137 (ec56481_1645_1_394 g) (ec56481_1645_1_843 g)

theorem ec56481_1645_1_854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_60 (ec56481_1645_1_394 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_60 ec56481_1645_1_137 (ec56481_1645_1_394 g) (ec56481_1645_1_843 g)

theorem ec56481_1645_1_855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_115 g) ec56481_1645_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_23 g) (ec56481_1645_1_115 g)) (Nat.add ec56481_1645_1_295 ec56481_1645_1_317) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_654 g (ec56481_1645_1_23 g) (ec56481_1645_1_115 g) ec56481_1645_1_295 ec56481_1645_1_317 (ec56481_1645_1_844 g)

theorem ec56481_1645_1_856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_20 g) ec56481_1645_1_367 → @LE.le.{0} Real Real.instLE (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_292 ec56481_1645_1_367) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_658 g (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) ec56481_1645_1_292 ec56481_1645_1_367 (ec56481_1645_1_842 g)

theorem ec56481_1645_1_868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1645_1_137)) (Nat.mul (nat_lit 100) ec56481_1645_1_279) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_661 g ec56481_1645_1_137 ec56481_1645_1_279 (nat_lit 100) (ec56481_1645_1_852 g)

theorem ec56481_1645_1_869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1645_1_137) (Nat.mul (nat_lit 1) ec56481_1645_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_653 g ec56481_1645_1_137 ec56481_1645_1_284 (nat_lit 1) (ec56481_1645_1_853 g)

theorem ec56481_1645_1_870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_33 (ec56481_1645_1_282 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_33 (ec56481_1645_1_152 g) (ec56481_1645_1_282 g) (ec56481_1645_1_854 g)

theorem ec56481_1645_1_871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_152 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_33 (ec56481_1645_1_152 g) (ec56481_1645_1_282 g) (ec56481_1645_1_854 g)

theorem ec56481_1645_1_872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_33 (ec56481_1645_1_152 g) (ec56481_1645_1_282 g) (ec56481_1645_1_854 g)

theorem ec56481_1645_1_884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) ec56481_1645_1_5 ec56481_1645_1_96 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_648 g ec56481_1645_1_5 (ec56481_1645_1_175 g) ec56481_1645_1_96 (ec56481_1645_1_870 g)

theorem ec56481_1645_1_885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (ec56481_1645_1_175 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 ec56481_1645_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g ec56481_1645_1_5 (ec56481_1645_1_175 g) ec56481_1645_1_96 (ec56481_1645_1_870 g)

theorem ec56481_1645_1_886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_175 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 ec56481_1645_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g ec56481_1645_1_5 (ec56481_1645_1_175 g) ec56481_1645_1_96 (ec56481_1645_1_870 g)

theorem ec56481_1645_1_887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_63 ec56481_1645_1_243 → @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_298 ec56481_1645_1_243) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_659 g ec56481_1645_1_150 ec56481_1645_1_63 ec56481_1645_1_298 ec56481_1645_1_243 (ec56481_1645_1_868 g)

theorem ec56481_1645_1_888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_133 g) ec56481_1645_1_436 → @Eq.{1} Real (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_261 ec56481_1645_1_436) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_660 g (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) ec56481_1645_1_261 ec56481_1645_1_436 (ec56481_1645_1_871 g)

theorem ec56481_1645_1_896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) ec56481_1645_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_225 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_649 g (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872846847900)) (ec56481_1645_1_884 g)

theorem ec56481_1645_1_897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_225 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_651 g (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872846847900)) (ec56481_1645_1_884 g)

theorem ec56481_1645_1_900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (ec56481_1645_1_196 g) ec56481_1645_1_374 → @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_249 ec56481_1645_1_374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g (ec56481_1645_1_175 g) (ec56481_1645_1_196 g) ec56481_1645_1_249 ec56481_1645_1_374 (ec56481_1645_1_886 g)

theorem ec56481_1645_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_1645_1_41)) (Nat.mul (nat_lit 10000000000) ec56481_1645_1_232) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_661 g ec56481_1645_1_41 ec56481_1645_1_232 (nat_lit 10000000000) (ec56481_1645_1_897 g)

theorem ec56481_1645_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec56481_1645_1_41) (Nat.mul (nat_lit 1048576) ec56481_1645_1_234) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_664 g (nat_lit 1048576) (ec56481_1645_1_896 g)

theorem ec56481_1645_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1645_1_41) (Nat.mul (nat_lit 70) ec56481_1645_1_234) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_664 g (nat_lit 70) (ec56481_1645_1_896 g)

theorem ec56481_1645_1_913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_294 g) (ec56481_1645_1_270 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_359 ec56481_1645_1_355) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_749 g (ec56481_1645_1_760 g)

theorem ec56481_1645_1_923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add (nat_lit 0) ec56481_1645_1_234) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_659 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 (nat_lit 0) ec56481_1645_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1645_1_650 g)) (ec56481_1645_1_896 g)

theorem ec56481_1645_1_924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add (nat_lit 0) ec56481_1645_1_234) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_923 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec56481_1645_1_926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) ec56481_1645_1_214 ec56481_1645_1_306 → @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_246 ec56481_1645_1_306) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_657 g ec56481_1645_1_65 ec56481_1645_1_214 ec56481_1645_1_246 ec56481_1645_1_306 (ec56481_1645_1_909 g)

theorem ec56481_1645_1_935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 107374176010238031985720319)) ec56481_1645_1_242) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_242 Bool.true (nat_lit 107374176010238031985720319) (ec56481_1645_1_924 g)

theorem ec56481_1645_1_949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_494 ec56481_1645_1_370) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_836 g (ec56481_1645_1_649 g ec56481_1645_1_171 (ec56481_1645_1_247 g) (ec56481_1645_1_608 g) (ec56481_1645_1_701 g))

theorem ec56481_1645_1_954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_356 ec56481_1645_1_333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_769 g (ec56481_1645_1_787 g)

theorem ec56481_1645_1_956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_22 g) (ec56481_1645_1_152 g)) (Nat.add ec56481_1645_1_377 ec56481_1645_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_654 g (ec56481_1645_1_22 g) (ec56481_1645_1_152 g) ec56481_1645_1_377 ec56481_1645_1_258 (ec56481_1645_1_649 g ec56481_1645_1_188 (ec56481_1645_1_22 g) (ec56481_1645_1_637 g) (ec56481_1645_1_694 g)) (ec56481_1645_1_872 g)

theorem ec56481_1645_1_966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_292 ec56481_1645_1_367) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_856 g (ec56481_1645_1_715 g)

theorem ec56481_1645_1_969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_249 ec56481_1645_1_374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_900 g (ec56481_1645_1_649 g ec56481_1645_1_173 (ec56481_1645_1_196 g) (ec56481_1645_1_615 g) (ec56481_1645_1_697 g))

theorem ec56481_1645_1_979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_312 ec56481_1645_1_334) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_832 g (ec56481_1645_1_788 g)

theorem ec56481_1645_1_982 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_319 ec56481_1645_1_332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_822 g (ec56481_1645_1_796 g)

theorem ec56481_1645_1_993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_192 g) ec56481_1645_1_149) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_783 g (ec56481_1645_1_869 g)

theorem ec56481_1645_1_994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_362 ec56481_1645_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_748 g (ec56481_1645_1_910 g)

theorem ec56481_1645_1_995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_307 ec56481_1645_1_324) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_845 g (ec56481_1645_1_810 g)

theorem ec56481_1645_1_1003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_23 g) (ec56481_1645_1_115 g)) (Nat.add ec56481_1645_1_295 ec56481_1645_1_317) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_855 g (ec56481_1645_1_824 g)

theorem ec56481_1645_1_1012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_247 g)) (ec56481_1645_1_229 ec56481_1645_1_171) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (Nat.add (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (Nat.mul (Nat.succ n) (Nat.add (ec56481_1645_1_229 ec56481_1645_1_171) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291) (ec56481_1645_1_229 ec56481_1645_1_171) (ec56481_1645_1_993 g)

theorem ec56481_1645_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_340 ec56481_1645_1_251) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_828 g (ec56481_1645_1_885 g)

theorem ec56481_1645_1_1024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_650 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_324 ec56481_1645_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_821 g (ec56481_1645_1_910 g)

theorem ec56481_1645_1_1027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_300 g) (ec56481_1645_1_321 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_388 ec56481_1645_1_451) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_659 g (ec56481_1645_1_300 g) (ec56481_1645_1_321 g) ec56481_1645_1_388 ec56481_1645_1_451 (ec56481_1645_1_661 g (ec56481_1645_1_288 g) ec56481_1645_1_387 (nat_lit 65536) (ec56481_1645_1_651 g ec56481_1645_1_200 (ec56481_1645_1_288 g) (ec56481_1645_1_639 g) (ec56481_1645_1_690 g))) (ec56481_1645_1_994 g)

theorem ec56481_1645_1_1031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_192 g) (ec56481_1645_1_38 g (ec56481_1645_1_152 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_345 ec56481_1645_1_472) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_785 g (ec56481_1645_1_956 g)

theorem ec56481_1645_1_1035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_246 ec56481_1645_1_306) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_926 g (ec56481_1645_1_833 g)

theorem ec56481_1645_1_1036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_246 ec56481_1645_1_306) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1035 g ec56481_1645_1_384

theorem ec56481_1645_1_1040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 10737417601023974)) ec56481_1645_1_423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_423 Bool.false (nat_lit 10737417601023974) (ec56481_1645_1_1036 g)

theorem ec56481_1645_1_1043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_298 ec56481_1645_1_243) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_887 g (ec56481_1645_1_911 g)

theorem ec56481_1645_1_1044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_298 ec56481_1645_1_243) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1043 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_1645_1_1048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 16383)) ec56481_1645_1_422) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_422 Bool.true (nat_lit 16383) (ec56481_1645_1_1044 g)

theorem ec56481_1645_1_1049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (Nat.add (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (Nat.mul (Nat.succ n) (Nat.add (ec56481_1645_1_229 ec56481_1645_1_171) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1012 g (ec56481_1645_1_651 g ec56481_1645_1_171 (ec56481_1645_1_247 g) (ec56481_1645_1_608 g) (ec56481_1645_1_701 g))

theorem ec56481_1645_1_1050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (Nat.add (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (Nat.mul (Nat.succ (nat_lit 1638399)) (Nat.add (ec56481_1645_1_229 ec56481_1645_1_171) (Nat.add ec56481_1645_1_347 ec56481_1645_1_291))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1049 g (nat_lit 1638399)

theorem ec56481_1645_1_1051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1050 g (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_1645_1_1054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_425 ec56481_1645_1_452) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_425 ec56481_1645_1_452 Bool.true Bool.false (ec56481_1645_1_1048 g)

theorem ec56481_1645_1_1055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_380 ec56481_1645_1_431) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_659 g (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) ec56481_1645_1_380 ec56481_1645_1_431 (ec56481_1645_1_661 g (ec56481_1645_1_22 g) ec56481_1645_1_376 (nat_lit 65536) (ec56481_1645_1_651 g ec56481_1645_1_188 (ec56481_1645_1_22 g) (ec56481_1645_1_637 g) (ec56481_1645_1_694 g))) (ec56481_1645_1_1024 g)

theorem ec56481_1645_1_1078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_261 ec56481_1645_1_436) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_888 g (ec56481_1645_1_1003 g)

theorem ec56481_1645_1_1140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (b : Real), (@LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) b → False) → @LT.lt.{0} Real Real.instLT b (ec56481_1645_1_187 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_198 g ℓ

theorem ec56481_1645_1_1141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_412 g ℓ

theorem ec56481_1645_1_1142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_413 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_413 g ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_418 g ℓ

theorem ec56481_1645_1_1144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) (ec56481_1645_1_144 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_55 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_610 g ℓ

theorem ec56481_1645_1_1145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_68 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_527 g ℓ

theorem ec56481_1645_1_1148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) ec56481_1645_1_30 (ec56481_1645_1_361 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_574 g ℓ

theorem ec56481_1645_1_1153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_413 g ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_417 g ℓ

theorem ec56481_1645_1_1155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_187 g ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_187 g ℓ) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_187 g ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_187 g ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_187 g ℓ))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_227 g ℓ

theorem ec56481_1645_1_1156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_415 g ℓ

theorem ec56481_1645_1_1157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_414 g ℓ

theorem ec56481_1645_1_1158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g)) → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_233 g) (ec56481_1645_1_1146 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (h : Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec56481_1645_1_1146 g ℓ) (ec56481_1645_1_233 g) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

lemma low_plus : g.low + 4 * g.margin = g.d := by
  unfold low margin
  rw [show 1 / (4 * g.C) = 1 / 4 * (1 / g.C) by rw [one_div_mul_one_div]]
  ring

@[reducible] noncomputable def ec96553_2064_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_2064_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) ec96553_2064_1_4

@[reducible] noncomputable def ec96553_2064_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_10

@[reducible] noncomputable def ec96553_2064_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_15

@[reducible] noncomputable def ec96553_2064_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_2064_1_3

@[reducible] noncomputable def ec96553_2064_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) ec96553_2064_1_11

@[reducible] noncomputable def ec96553_2064_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_2064_1_7

@[reducible] noncomputable def ec96553_2064_1_33 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec96553_2064_1_14

@[reducible] noncomputable def ec96553_2064_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) ec96553_2064_1_16

@[reducible] noncomputable def ec96553_2064_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8

@[reducible] noncomputable def ec96553_2064_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_2064_1_17

@[reducible] noncomputable def ec96553_2064_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec96553_2064_1_1

@[reducible] noncomputable def ec96553_2064_1_39 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) ec96553_2064_1_8

@[reducible] noncomputable def ec96553_2064_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_14

@[reducible] noncomputable def ec96553_2064_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec96553_2064_1_2

@[reducible] noncomputable def ec96553_2064_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_42

@[reducible] noncomputable def ec96553_2064_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_42

@[reducible] noncomputable def ec96553_2064_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_2064_1_24 g)

@[reducible] noncomputable def ec96553_2064_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_2064_1_36

@[reducible] noncomputable def ec96553_2064_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_41

@[reducible] noncomputable def ec96553_2064_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_29

@[reducible] noncomputable def ec96553_2064_1_62 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) ec96553_2064_1_35

@[reducible] noncomputable def ec96553_2064_1_63 :
    Nat :=
  ec96553_2064_1_50 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35

@[reducible] noncomputable def ec96553_2064_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) ec96553_2064_1_26

@[reducible] noncomputable def ec96553_2064_1_66 :
    Nat :=
  ec96553_2064_1_53 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec96553_2064_1_37

@[reducible] noncomputable def ec96553_2064_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) ec96553_2064_1_34

@[reducible] noncomputable def ec96553_2064_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_2064_1_30

@[reducible] noncomputable def ec96553_2064_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_27

@[reducible] noncomputable def ec96553_2064_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) ec96553_2064_1_31

@[reducible] noncomputable def ec96553_2064_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_72

@[reducible] noncomputable def ec96553_2064_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_65

@[reducible] noncomputable def ec96553_2064_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_72

@[reducible] noncomputable def ec96553_2064_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_65

@[reducible] noncomputable def ec96553_2064_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_59

@[reducible] noncomputable def ec96553_2064_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_59

@[reducible] noncomputable def ec96553_2064_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_67

@[reducible] noncomputable def ec96553_2064_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_68

@[reducible] noncomputable def ec96553_2064_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_68

@[reducible] noncomputable def ec96553_2064_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_67

theorem ec96553_2064_1_94 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 s ec96553_2064_1_64 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4428) ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59

theorem ec96553_2064_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4428) ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_97 :
    Nat :=
  ec96553_2064_1_79 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_98 :
    Nat :=
  ec96553_2064_1_76 (nat_lit 1)

theorem ec96553_2064_1_100 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4428) ec96553_2064_1_64 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4428) ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_101 :
    Nat :=
  ec96553_2064_1_75 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_102 :
    Nat :=
  ec96553_2064_1_83 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_104 :
    Nat :=
  ec96553_2064_1_80 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_107 :
    Nat :=
  ec96553_2064_1_53 ec96553_2064_1_2

@[reducible] noncomputable def ec96553_2064_1_108 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_2064_1_66

@[reducible] noncomputable def ec96553_2064_1_110 :
    Nat :=
  ec96553_2064_1_73 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_61

theorem ec96553_2064_1_114 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4428) ec96553_2064_1_64 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4428) ec96553_2064_1_64

theorem ec96553_2064_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4428) ec96553_2064_1_64

theorem ec96553_2064_1_117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4428) ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_118 :
    Nat :=
  ec96553_2064_1_84 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_120 :
    Nat :=
  ec96553_2064_1_86 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_121 :
    Nat :=
  ec96553_2064_1_81 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_122 :
    Nat :=
  ec96553_2064_1_93 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_123 :
    Nat :=
  ec96553_2064_1_87 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_71

@[reducible] noncomputable def ec96553_2064_1_125 :
    Nat :=
  ec96553_2064_1_88 (nat_lit 1)

theorem ec96553_2064_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 s ec96553_2064_1_59 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec96553_2064_1_59

theorem ec96553_2064_1_127 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec96553_2064_1_59 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec96553_2064_1_59

@[reducible] noncomputable def ec96553_2064_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) ec96553_2064_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64

@[reducible] noncomputable def ec96553_2064_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_124

@[reducible] noncomputable def ec96553_2064_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_124

@[reducible] noncomputable def ec96553_2064_1_135 :
    Nat :=
  Nat.mul (nat_lit 851) ec96553_2064_1_101

@[reducible] noncomputable def ec96553_2064_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7832))

@[reducible] noncomputable def ec96553_2064_1_137 :
    Nat :=
  ec96553_2064_1_76 ec96553_2064_1_11

@[reducible] noncomputable def ec96553_2064_1_138 :
    Nat :=
  ec96553_2064_1_73 ec96553_2064_1_8

@[reducible] noncomputable def ec96553_2064_1_141 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_2064_1_125

@[reducible] noncomputable def ec96553_2064_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35280))

@[reducible] noncomputable def ec96553_2064_1_143 :
    Nat :=
  Nat.mul (nat_lit 851) ec96553_2064_1_110

@[reducible] noncomputable def ec96553_2064_1_144 :
    Nat :=
  Nat.mul (nat_lit 851) ec96553_2064_1_123

@[reducible] noncomputable def ec96553_2064_1_145 :
    Nat :=
  ec96553_2064_1_133 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_146 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_2064_1_118

@[reducible] noncomputable def ec96553_2064_1_147 :
    Nat :=
  ec96553_2064_1_83 ec96553_2064_1_14

@[reducible] noncomputable def ec96553_2064_1_148 :
    Nat :=
  ec96553_2064_1_84 ec96553_2064_1_14

@[reducible] noncomputable def ec96553_2064_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3296768))

@[reducible] noncomputable def ec96553_2064_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5452))

@[reducible] noncomputable def ec96553_2064_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec96553_2064_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec96553_2064_1_155 :
    Nat :=
  Nat.mul (nat_lit 595) ec96553_2064_1_97

@[reducible] noncomputable def ec96553_2064_1_156 :
    Nat :=
  ec96553_2064_1_79 ec96553_2064_1_4

@[reducible] noncomputable def ec96553_2064_1_159 :
    Nat :=
  ec96553_2064_1_81 ec96553_2064_1_4

@[reducible] noncomputable def ec96553_2064_1_160 :
    Nat :=
  ec96553_2064_1_88 ec96553_2064_1_16

@[reducible] noncomputable def ec96553_2064_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec96553_2064_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec96553_2064_1_163 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_2064_1_98

@[reducible] noncomputable def ec96553_2064_1_164 :
    Nat :=
  ec96553_2064_1_80 ec96553_2064_1_11

@[reducible] noncomputable def ec96553_2064_1_166 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_2064_1_123

@[reducible] noncomputable def ec96553_2064_1_167 :
    Nat :=
  ec96553_2064_1_87 ec96553_2064_1_16

@[reducible] noncomputable def ec96553_2064_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec96553_2064_1_169 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_2064_1_107

@[reducible] noncomputable def ec96553_2064_1_170 :
    Nat :=
  ec96553_2064_1_86 ec96553_2064_1_1

@[reducible] noncomputable def ec96553_2064_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec96553_2064_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec96553_2064_1_173 :
    Nat :=
  ec96553_2064_1_134 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_174 :
    Nat :=
  ec96553_2064_1_75 ec96553_2064_1_8

@[reducible] noncomputable def ec96553_2064_1_175 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_2064_1_102

@[reducible] noncomputable def ec96553_2064_1_176 :
    Nat :=
  ec96553_2064_1_93 ec96553_2064_1_1

@[reducible] noncomputable def ec96553_2064_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) (nat_lit 1)) :=
  ec96553_2064_1_5 ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428))

@[reducible] noncomputable def ec96553_2064_1_179 :
    Nat → Nat :=
  Nat.add ec96553_2064_1_174

@[reducible] noncomputable def ec96553_2064_1_180 :
    Nat → Nat :=
  Nat.add ec96553_2064_1_175

@[reducible] noncomputable def ec96553_2064_1_183 :
    Nat :=
  Nat.mul (nat_lit 595) ec96553_2064_1_173

@[reducible] noncomputable def ec96553_2064_1_184 :
    Nat :=
  ec96553_2064_1_79 ec96553_2064_1_26

@[reducible] noncomputable def ec96553_2064_1_185 :
    Nat :=
  ec96553_2064_1_75 ec96553_2064_1_35

@[reducible] noncomputable def ec96553_2064_1_186 :
    Nat :=
  ec96553_2064_1_81 ec96553_2064_1_26

@[reducible] noncomputable def ec96553_2064_1_187 :
    Nat :=
  ec96553_2064_1_80 ec96553_2064_1_31

@[reducible] noncomputable def ec96553_2064_1_189 :
    Nat :=
  Nat.mul (nat_lit 851) ec96553_2064_1_138

@[reducible] noncomputable def ec96553_2064_1_192 :
    Nat :=
  ec96553_2064_1_133 ec96553_2064_1_10

@[reducible] noncomputable def ec96553_2064_1_194 :
    Nat :=
  ec96553_2064_1_87 ec96553_2064_1_34

@[reducible] noncomputable def ec96553_2064_1_196 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_2064_1_159

@[reducible] noncomputable def ec96553_2064_1_197 :
    Nat :=
  ec96553_2064_1_76 ec96553_2064_1_31

@[reducible] noncomputable def ec96553_2064_1_198 :
    Nat :=
  ec96553_2064_1_86 ec96553_2064_1_37

@[reducible] noncomputable def ec96553_2064_1_199 :
    Nat :=
  ec96553_2064_1_73 ec96553_2064_1_35

@[reducible] noncomputable def ec96553_2064_1_200 :
    Nat :=
  ec96553_2064_1_83 ec96553_2064_1_41

@[reducible] noncomputable def ec96553_2064_1_202 :
    Nat :=
  ec96553_2064_1_88 ec96553_2064_1_34

@[reducible] noncomputable def ec96553_2064_1_203 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_138

@[reducible] noncomputable def ec96553_2064_1_206 :
    Nat :=
  ec96553_2064_1_93 ec96553_2064_1_37

@[reducible] noncomputable def ec96553_2064_1_207 :
    Nat :=
  ec96553_2064_1_84 ec96553_2064_1_41

@[reducible] noncomputable def ec96553_2064_1_208 :
    Nat :=
  ec96553_2064_1_134 ec96553_2064_1_10

@[reducible] noncomputable def ec96553_2064_1_210 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_160

@[reducible] noncomputable def ec96553_2064_1_212 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_2064_1_156

@[reducible] noncomputable def ec96553_2064_1_213 :
    Nat :=
  Nat.mul (nat_lit 595) ec96553_2064_1_176

@[reducible] noncomputable def ec96553_2064_1_214 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 802383)) ec96553_2064_1_166

@[reducible] noncomputable def ec96553_2064_1_215 :
    Nat :=
  ec96553_2064_1_134 ec96553_2064_1_27

@[reducible] noncomputable def ec96553_2064_1_216 :
    Nat :=
  Nat.mul (nat_lit 16) ec96553_2064_1_194

@[reducible] noncomputable def ec96553_2064_1_217 :
    Nat :=
  ec96553_2064_1_133 ec96553_2064_1_27

@[reducible] noncomputable def ec96553_2064_1_220 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_2064_1_207

@[reducible] noncomputable def ec96553_2064_1_221 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_199

@[reducible] noncomputable def ec96553_2064_1_223 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_2064_1_198

@[reducible] noncomputable def ec96553_2064_1_224 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_2064_1_202

@[reducible] noncomputable def ec96553_2064_1_226 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_185

@[reducible] noncomputable def ec96553_2064_1_228 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_2064_1_197

@[reducible] noncomputable def ec96553_2064_1_229 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_2064_1_187

@[reducible] noncomputable def ec96553_2064_1_231 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_2064_1_208

@[reducible] noncomputable def ec96553_2064_1_233 :
    Nat :=
  ec96553_2064_1_133 ec96553_2064_1_71

@[reducible] noncomputable def ec96553_2064_1_234 :
    Nat :=
  ec96553_2064_1_134 ec96553_2064_1_71

@[reducible] noncomputable def ec96553_2064_1_238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_178 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_2064_1_38

@[reducible] noncomputable def ec96553_2064_1_239 :
    Nat :=
  Nat.add ec96553_2064_1_63 ec96553_2064_1_169

@[reducible] noncomputable def ec96553_2064_1_242 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_233

@[reducible] noncomputable def ec96553_2064_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) ec96553_2064_1_10 ec96553_2064_1_18 ec96553_2064_1_152

@[reducible] noncomputable def ec96553_2064_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_33 (ec96553_2064_1_24 g) ec96553_2064_1_153

@[reducible] noncomputable def ec96553_2064_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_2064_1_15 ec96553_2064_1_20 ec96553_2064_1_171

@[reducible] noncomputable def ec96553_2064_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) ec96553_2064_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) ec96553_2064_1_4 ec96553_2064_1_21 ec96553_2064_1_136

@[reducible] noncomputable def ec96553_2064_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_2064_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec96553_2064_1_3 ec96553_2064_1_23 ec96553_2064_1_154

@[reducible] noncomputable def ec96553_2064_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  ec96553_2064_1_39 ec96553_2064_1_25 ec96553_2064_1_177

@[reducible] noncomputable def ec96553_2064_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_14) :=
  ec96553_2064_1_33 ec96553_2064_1_20 ec96553_2064_1_153

@[reducible] noncomputable def ec96553_2064_1_251 :
    Nat :=
  Nat.add ec96553_2064_1_170 ec96553_2064_1_122

@[reducible] noncomputable def ec96553_2064_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_2064_1_238 g)

@[reducible] noncomputable def ec96553_2064_1_256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_2064_1_252 g)

@[reducible] noncomputable def ec96553_2064_1_257 :
    Nat :=
  Nat.add ec96553_2064_1_185 ec96553_2064_1_110

@[reducible] noncomputable def ec96553_2064_1_258 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec96553_2064_1_251

@[reducible] noncomputable def ec96553_2064_1_260 :
    Nat :=
  Nat.add ec96553_2064_1_196 ec96553_2064_1_155

@[reducible] noncomputable def ec96553_2064_1_261 :
    Nat :=
  Nat.add ec96553_2064_1_199 ec96553_2064_1_138

@[reducible] noncomputable def ec96553_2064_1_263 :
    Nat :=
  Nat.add ec96553_2064_1_143 ec96553_2064_1_203

@[reducible] noncomputable def ec96553_2064_1_264 :
    Nat :=
  ec96553_2064_1_179 ec96553_2064_1_185

@[reducible] noncomputable def ec96553_2064_1_265 :
    Nat :=
  Nat.add ec96553_2064_1_192 ec96553_2064_1_173

@[reducible] noncomputable def ec96553_2064_1_267 :
    Nat :=
  Nat.add ec96553_2064_1_210 ec96553_2064_1_144

@[reducible] noncomputable def ec96553_2064_1_268 :
    Nat :=
  Nat.add ec96553_2064_1_200 ec96553_2064_1_148

@[reducible] noncomputable def ec96553_2064_1_269 :
    Nat :=
  ec96553_2064_1_179 ec96553_2064_1_199

@[reducible] noncomputable def ec96553_2064_1_270 :
    Nat → Nat :=
  Nat.add ec96553_2064_1_263

@[reducible] noncomputable def ec96553_2064_1_271 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_257

@[reducible] noncomputable def ec96553_2064_1_273 :
    Nat :=
  Nat.add ec96553_2064_1_224 ec96553_2064_1_167

@[reducible] noncomputable def ec96553_2064_1_274 :
    Nat :=
  Nat.add ec96553_2064_1_186 ec96553_2064_1_212

@[reducible] noncomputable def ec96553_2064_1_276 :
    Nat :=
  Nat.add ec96553_2064_1_163 ec96553_2064_1_229

@[reducible] noncomputable def ec96553_2064_1_277 :
    Nat :=
  Nat.add ec96553_2064_1_226 ec96553_2064_1_143

@[reducible] noncomputable def ec96553_2064_1_278 :
    Nat :=
  ec96553_2064_1_180 ec96553_2064_1_220

@[reducible] noncomputable def ec96553_2064_1_279 :
    Nat :=
  Nat.add ec96553_2064_1_228 ec96553_2064_1_164

@[reducible] noncomputable def ec96553_2064_1_281 :
    Nat :=
  Nat.add ec96553_2064_1_141 ec96553_2064_1_216

@[reducible] noncomputable def ec96553_2064_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec96553_2064_1_260

@[reducible] noncomputable def ec96553_2064_1_283 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_269

@[reducible] noncomputable def ec96553_2064_1_284 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_261

@[reducible] noncomputable def ec96553_2064_1_285 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_264

@[reducible] noncomputable def ec96553_2064_1_286 :
    Nat :=
  ec96553_2064_1_13 ec96553_2064_1_265

@[reducible] noncomputable def ec96553_2064_1_287 :
    Nat :=
  ec96553_2064_1_9 ec96553_2064_1_268

@[reducible] noncomputable def ec96553_2064_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec96553_2064_1_267

@[reducible] noncomputable def ec96553_2064_1_291 :
    Nat :=
  Nat.add ec96553_2064_1_189 ec96553_2064_1_221

@[reducible] noncomputable def ec96553_2064_1_292 :
    Nat :=
  Nat.add ec96553_2064_1_223 ec96553_2064_1_213

@[reducible] noncomputable def ec96553_2064_1_295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec96553_2064_1_281

@[reducible] noncomputable def ec96553_2064_1_296 :
    Nat :=
  ec96553_2064_1_13 ec96553_2064_1_274

@[reducible] noncomputable def ec96553_2064_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec96553_2064_1_276

@[reducible] noncomputable def ec96553_2064_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec96553_2064_1_273

@[reducible] noncomputable def ec96553_2064_1_299 :
    Nat :=
  ec96553_2064_1_9 ec96553_2064_1_279

@[reducible] noncomputable def ec96553_2064_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) ec96553_2064_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) ec96553_2064_1_26 ec96553_2064_1_19 ec96553_2064_1_247

@[reducible] noncomputable def ec96553_2064_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_2064_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec96553_2064_1_30 ec96553_2064_1_21 ec96553_2064_1_248

@[reducible] noncomputable def ec96553_2064_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  ec96553_2064_1_62 ec96553_2064_1_22 ec96553_2064_1_249

@[reducible] noncomputable def ec96553_2064_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_2064_1_29 ec96553_2064_1_18 ec96553_2064_1_246

@[reducible] noncomputable def ec96553_2064_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) ec96553_2064_1_27 ec96553_2064_1_22 ec96553_2064_1_244

@[reducible] noncomputable def ec96553_2064_1_309 :
    Nat :=
  Nat.add ec96553_2064_1_231 ec96553_2064_1_234

@[reducible] noncomputable def ec96553_2064_1_310 :
    Nat :=
  Nat.add ec96553_2064_1_242 ec96553_2064_1_183

@[reducible] noncomputable def ec96553_2064_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_178 (ec96553_2064_1_238 g) ec96553_2064_1_40

@[reducible] noncomputable def ec96553_2064_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) ec96553_2064_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) ec96553_2064_1_11 (ec96553_2064_1_252 g) ec96553_2064_1_142

@[reducible] noncomputable def ec96553_2064_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_2064_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec96553_2064_1_17 ec96553_2064_1_253 ec96553_2064_1_168

@[reducible] noncomputable def ec96553_2064_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec96553_2064_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec96553_2064_1_1 ec96553_2064_1_253 ec96553_2064_1_172

@[reducible] noncomputable def ec96553_2064_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_2064_1_315 g)

@[reducible] noncomputable def ec96553_2064_1_323 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_0 (ec96553_2064_1_315 g)

@[reducible] noncomputable def ec96553_2064_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec96553_2064_1_129 ec96553_2064_1_304

@[reducible] noncomputable def ec96553_2064_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302

theorem ec96553_2064_1_326 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302

theorem ec96553_2064_1_327 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302

theorem ec96553_2064_1_330 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 ec96553_2064_1_65 ec96553_2064_1_302 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302

theorem ec96553_2064_1_333 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 ec96553_2064_1_64 ec96553_2064_1_304 :=
  ec96553_2064_1_94 ec96553_2064_1_304

theorem ec96553_2064_1_334 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  ec96553_2064_1_115 ec96553_2064_1_304

theorem ec96553_2064_1_335 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7832) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302

@[reducible] noncomputable def ec96553_2064_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303

theorem ec96553_2064_1_338 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 d t :=
  ec96553_2064_1_96 ec96553_2064_1_304

theorem ec96553_2064_1_339 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  ec96553_2064_1_117 ec96553_2064_1_304

@[reducible] noncomputable def ec96553_2064_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec96553_2064_1_321 g)

@[reducible] noncomputable def ec96553_2064_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_2064_1_323 g)

theorem ec96553_2064_1_343 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_325 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_325

theorem ec96553_2064_1_344 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_325 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_325 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_325

theorem ec96553_2064_1_345 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_325

theorem ec96553_2064_1_346 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_324

@[reducible] noncomputable def ec96553_2064_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) (nat_lit 1)) :=
  ec96553_2064_1_5 ec96553_2064_1_317 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428))

@[reducible] noncomputable def ec96553_2064_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec96553_2064_1_342 g)

@[reducible] noncomputable def ec96553_2064_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) ec96553_2064_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) ec96553_2064_1_71 ec96553_2064_1_19 ec96553_2064_1_306

@[reducible] noncomputable def ec96553_2064_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_2064_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_2064_1_61 ec96553_2064_1_23 ec96553_2064_1_305

@[reducible] noncomputable def ec96553_2064_1_353 :
    Nat :=
  Nat.add ec96553_2064_1_214 ec96553_2064_1_298

@[reducible] noncomputable def ec96553_2064_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec96553_2064_1_41 ec96553_2064_1_320

@[reducible] noncomputable def ec96553_2064_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_2064_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec96553_2064_1_36 ec96553_2064_1_21 ec96553_2064_1_318

@[reducible] noncomputable def ec96553_2064_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec96553_2064_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec96553_2064_1_37 ec96553_2064_1_21 ec96553_2064_1_319

@[reducible] noncomputable def ec96553_2064_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) ec96553_2064_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) ec96553_2064_1_31 (ec96553_2064_1_24 g) (ec96553_2064_1_316 g)

@[reducible] noncomputable def ec96553_2064_1_359 :
    Nat :=
  Nat.add ec96553_2064_1_217 ec96553_2064_1_309

@[reducible] noncomputable def ec96553_2064_1_360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_222 (ec96553_2064_1_315 g)

@[reducible] noncomputable def ec96553_2064_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec96553_2064_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec96553_2064_1_2 ec96553_2064_1_312 ec96553_2064_1_162

@[reducible] noncomputable def ec96553_2064_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_204 (ec96553_2064_1_323 g)

@[reducible] noncomputable def ec96553_2064_1_364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_2064_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec96553_2064_1_7 ec96553_2064_1_314 ec96553_2064_1_161

@[reducible] noncomputable def ec96553_2064_1_365 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_359

@[reducible] noncomputable def ec96553_2064_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  ec96553_2064_1_39 ec96553_2064_1_54 ec96553_2064_1_349

@[reducible] noncomputable def ec96553_2064_1_367 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  ec96553_2064_1_39 ec96553_2064_1_317 ec96553_2064_1_177

@[reducible] noncomputable def ec96553_2064_1_368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) ec96553_2064_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) ec96553_2064_1_16 (ec96553_2064_1_321 g) ec96553_2064_1_150

@[reducible] noncomputable def ec96553_2064_1_369 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_2064_1_362 g)

@[reducible] noncomputable def ec96553_2064_1_370 :
    Nat :=
  ec96553_2064_1_270 ec96553_2064_1_283

theorem ec96553_2064_1_371 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351

theorem ec96553_2064_1_372 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 ec96553_2064_1_124 ec96553_2064_1_351 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351

theorem ec96553_2064_1_375 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351

@[reducible] noncomputable def ec96553_2064_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352

@[reducible] noncomputable def ec96553_2064_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351

theorem ec96553_2064_1_379 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351

theorem ec96553_2064_1_381 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_378

theorem ec96553_2064_1_385 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_378

theorem ec96553_2064_1_386 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_378

@[reducible] noncomputable def ec96553_2064_1_388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec96553_2064_1_369 g)

theorem ec96553_2064_1_390 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_378 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_378

theorem ec96553_2064_1_391 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_378 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_378

theorem ec96553_2064_1_393 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 ec96553_2064_1_67 ec96553_2064_1_356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356

theorem ec96553_2064_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_72 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)

theorem ec96553_2064_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) ec96553_2064_1_72 (ec96553_2064_1_357 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)

@[reducible] noncomputable def ec96553_2064_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)

theorem ec96553_2064_1_397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)

theorem ec96553_2064_1_398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_72 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g)

@[reducible] noncomputable def ec96553_2064_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355

@[reducible] noncomputable def ec96553_2064_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_39 (ec96553_2064_1_342 g) ec96553_2064_1_177

@[reducible] noncomputable def ec96553_2064_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356

theorem ec96553_2064_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356

theorem ec96553_2064_1_406 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356

theorem ec96553_2064_1_407 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356

theorem ec96553_2064_1_408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_404

theorem ec96553_2064_1_409 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361

theorem ec96553_2064_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361

theorem ec96553_2064_1_412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_396 g)

theorem ec96553_2064_1_415 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_404 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_404

theorem ec96553_2064_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_396 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_396 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_396 g)

theorem ec96553_2064_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 ec96553_2064_1_42 ec96553_2064_1_361 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361

theorem ec96553_2064_1_418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_396 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_396 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_396 g)

theorem ec96553_2064_1_419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_404

@[reducible] noncomputable def ec96553_2064_1_420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361

@[reducible] noncomputable def ec96553_2064_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364

@[reducible] noncomputable def ec96553_2064_1_425 :
    Nat :=
  Nat.add ec96553_2064_1_295 ec96553_2064_1_289

@[reducible] noncomputable def ec96553_2064_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  ec96553_2064_1_62 ec96553_2064_1_25 ec96553_2064_1_366

@[reducible] noncomputable def ec96553_2064_1_430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_41) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_354 (ec96553_2064_1_245 g)

@[reducible] noncomputable def ec96553_2064_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_2064_1_41) :=
  ec96553_2064_1_354 ec96553_2064_1_250

@[reducible] noncomputable def ec96553_2064_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_8) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_39 (ec96553_2064_1_369 g) ec96553_2064_1_177

theorem ec96553_2064_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  ec96553_2064_1_115 ec96553_2064_1_429

theorem ec96553_2064_1_434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 d t :=
  ec96553_2064_1_96 ec96553_2064_1_429

@[reducible] noncomputable def ec96553_2064_1_435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec96553_2064_1_129 ec96553_2064_1_429

theorem ec96553_2064_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 ec96553_2064_1_64 ec96553_2064_1_429 :=
  ec96553_2064_1_94 ec96553_2064_1_429

theorem ec96553_2064_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  ec96553_2064_1_117 ec96553_2064_1_429

theorem ec96553_2064_1_439 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_435

theorem ec96553_2064_1_440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_435 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_435

@[reducible] noncomputable def ec96553_2064_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec96553_2064_1_95 ec96553_2064_1_431

@[reducible] noncomputable def ec96553_2064_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_95 (ec96553_2064_1_430 g)

@[reducible] noncomputable def ec96553_2064_1_455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) ec96553_2064_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) ec96553_2064_1_34 (ec96553_2064_1_252 g) (ec96553_2064_1_368 g)

@[reducible] noncomputable def ec96553_2064_1_457 :
    Nat :=
  Nat.add ec96553_2064_1_310 ec96553_2064_1_365

theorem ec96553_2064_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_68 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)

theorem ec96553_2064_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_68 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)

theorem ec96553_2064_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3296768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3296768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3296768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)

@[reducible] noncomputable def ec96553_2064_1_461 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)

theorem ec96553_2064_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) ec96553_2064_1_68 (ec96553_2064_1_455 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)

theorem ec96553_2064_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_461 g)

theorem ec96553_2064_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_2064_1_461 g)

theorem ec96553_2064_1_465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_461 g)

theorem ec96553_2064_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_461 g)

theorem ec96553_2064_1_467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_461 g)

@[reducible] noncomputable def ec96553_2064_1_468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_62 (ec96553_2064_1_321 g) (ec96553_2064_1_401 g)

theorem ec96553_2064_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 ec96553_2064_1_35 ec96553_2064_1_249 :=
  ec96553_2064_1_338 ec96553_2064_1_35 ec96553_2064_1_22 ec96553_2064_1_249 ec96553_2064_1_333

theorem ec96553_2064_1_471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 ec96553_2064_1_26 ec96553_2064_1_247 :=
  ec96553_2064_1_327 ec96553_2064_1_26 ec96553_2064_1_19 ec96553_2064_1_247 ec96553_2064_1_330

theorem ec96553_2064_1_472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_96 (ec96553_2064_1_468 g)

theorem ec96553_2064_1_473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_115 (ec96553_2064_1_468 g)

theorem ec96553_2064_1_474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) ec96553_2064_1_64 (ec96553_2064_1_468 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_94 (ec96553_2064_1_468 g)

@[reducible] noncomputable def ec96553_2064_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_129 (ec96553_2064_1_468 g)

theorem ec96553_2064_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_117 (ec96553_2064_1_468 g)

theorem ec96553_2064_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_475 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_475 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_475 g)

@[reducible] noncomputable def ec96553_2064_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_62 (ec96553_2064_1_369 g) ec96553_2064_1_367

@[reducible] noncomputable def ec96553_2064_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) ec96553_2064_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_62 (ec96553_2064_1_342 g) (ec96553_2064_1_432 g)

@[reducible] noncomputable def ec96553_2064_1_480 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_129 (ec96553_2064_1_478 g)

theorem ec96553_2064_1_481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) ec96553_2064_1_64 (ec96553_2064_1_478 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_94 (ec96553_2064_1_478 g)

theorem ec96553_2064_1_482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_115 (ec96553_2064_1_478 g)

theorem ec96553_2064_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_96 (ec96553_2064_1_478 g)

theorem ec96553_2064_1_484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_117 (ec96553_2064_1_478 g)

theorem ec96553_2064_1_485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_480 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_480 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_480 g)

theorem ec96553_2064_1_486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_480 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_480 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_480 g)

theorem ec96553_2064_1_487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_96 (ec96553_2064_1_479 g)

theorem ec96553_2064_1_488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_117 (ec96553_2064_1_479 g)

@[reducible] noncomputable def ec96553_2064_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_129 (ec96553_2064_1_479 g)

theorem ec96553_2064_1_490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_64 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_115 (ec96553_2064_1_479 g)

theorem ec96553_2064_1_491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) ec96553_2064_1_64 (ec96553_2064_1_479 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_94 (ec96553_2064_1_479 g)

theorem ec96553_2064_1_492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_489 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_489 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_489 g)

theorem ec96553_2064_1_493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_489 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_489 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_489 g)

theorem ec96553_2064_1_495 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 ec96553_2064_1_71 ec96553_2064_1_306 :=
  ec96553_2064_1_379 ec96553_2064_1_71 ec96553_2064_1_19 ec96553_2064_1_306 ec96553_2064_1_372

theorem ec96553_2064_1_497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) ec96553_2064_1_31 (ec96553_2064_1_316 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_397 g ec96553_2064_1_31 (ec96553_2064_1_24 g) (ec96553_2064_1_316 g) (ec96553_2064_1_395 g)

theorem ec96553_2064_1_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 ec96553_2064_1_37 ec96553_2064_1_319 :=
  ec96553_2064_1_406 ec96553_2064_1_37 ec96553_2064_1_21 ec96553_2064_1_319 ec96553_2064_1_393

theorem ec96553_2064_1_499 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 ec96553_2064_1_2 ec96553_2064_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 ec96553_2064_1_2 ec96553_2064_1_312 ec96553_2064_1_162 ec96553_2064_1_417

theorem ec96553_2064_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_304 ec96553_2064_1_8 ec96553_2064_1_177 :=
  ec96553_2064_1_338 ec96553_2064_1_8 ec96553_2064_1_25 ec96553_2064_1_177 ec96553_2064_1_470

theorem ec96553_2064_1_502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 ec96553_2064_1_4 ec96553_2064_1_136 :=
  ec96553_2064_1_327 ec96553_2064_1_4 ec96553_2064_1_21 ec96553_2064_1_136 ec96553_2064_1_471

theorem ec96553_2064_1_504 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 ec96553_2064_1_35 ec96553_2064_1_366 :=
  ec96553_2064_1_434 ec96553_2064_1_35 ec96553_2064_1_25 ec96553_2064_1_366 ec96553_2064_1_436

theorem ec96553_2064_1_508 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 ec96553_2064_1_27 ec96553_2064_1_244 :=
  ec96553_2064_1_379 ec96553_2064_1_27 ec96553_2064_1_22 ec96553_2064_1_244 ec96553_2064_1_495

theorem ec96553_2064_1_509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) ec96553_2064_1_11 ec96553_2064_1_142 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_397 g ec96553_2064_1_11 (ec96553_2064_1_252 g) ec96553_2064_1_142 (ec96553_2064_1_497 g)

theorem ec96553_2064_1_510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 ec96553_2064_1_1 ec96553_2064_1_172 :=
  ec96553_2064_1_406 ec96553_2064_1_1 ec96553_2064_1_253 ec96553_2064_1_172 ec96553_2064_1_498

theorem ec96553_2064_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) ec96553_2064_1_34 (ec96553_2064_1_368 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_460 g ec96553_2064_1_34 (ec96553_2064_1_252 g) (ec96553_2064_1_368 g) (ec96553_2064_1_462 g)

theorem ec96553_2064_1_515 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 ec96553_2064_1_10 ec96553_2064_1_152 :=
  ec96553_2064_1_379 ec96553_2064_1_10 ec96553_2064_1_18 ec96553_2064_1_152 ec96553_2064_1_508

theorem ec96553_2064_1_517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) ec96553_2064_1_35 (ec96553_2064_1_401 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_472 g ec96553_2064_1_35 (ec96553_2064_1_321 g) (ec96553_2064_1_401 g) (ec96553_2064_1_474 g)

theorem ec96553_2064_1_518 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 ec96553_2064_1_429 ec96553_2064_1_8 ec96553_2064_1_349 :=
  ec96553_2064_1_434 ec96553_2064_1_8 ec96553_2064_1_54 ec96553_2064_1_349 ec96553_2064_1_504

theorem ec96553_2064_1_519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) ec96553_2064_1_35 ec96553_2064_1_367 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_483 g ec96553_2064_1_35 (ec96553_2064_1_369 g) ec96553_2064_1_367 (ec96553_2064_1_481 g)

theorem ec96553_2064_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) ec96553_2064_1_35 (ec96553_2064_1_432 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_487 g ec96553_2064_1_35 (ec96553_2064_1_342 g) (ec96553_2064_1_432 g) (ec96553_2064_1_491 g)

theorem ec96553_2064_1_522 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351) ec96553_2064_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_124 (nat_lit 1)) :=
  ec96553_2064_1_371 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5452)) ec96553_2064_1_515

theorem ec96553_2064_1_523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) ec96553_2064_1_16 ec96553_2064_1_150 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_460 g ec96553_2064_1_16 (ec96553_2064_1_321 g) ec96553_2064_1_150 (ec96553_2064_1_512 g)

theorem ec96553_2064_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_468 g) ec96553_2064_1_8 ec96553_2064_1_177 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_472 g ec96553_2064_1_8 (ec96553_2064_1_342 g) ec96553_2064_1_177 (ec96553_2064_1_517 g)

theorem ec96553_2064_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g)) ec96553_2064_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_68 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_458 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3296768)) (ec96553_2064_1_523 g)

theorem ec96553_2064_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_478 g) ec96553_2064_1_8 ec96553_2064_1_177 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_483 g ec96553_2064_1_8 ec96553_2064_1_317 ec96553_2064_1_177 (ec96553_2064_1_519 g)

theorem ec96553_2064_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4428) ec96553_2064_1_64 (ec96553_2064_1_479 g) ec96553_2064_1_8 ec96553_2064_1_177 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_487 g ec96553_2064_1_8 (ec96553_2064_1_369 g) ec96553_2064_1_177 (ec96553_2064_1_520 g)

theorem ec96553_2064_1_528 :
    @LE.le.{0} Real Real.instLE ec96553_2064_1_103 ec96553_2064_1_47 :=
  ec96553_2064_1_100 ec96553_2064_1_304 (Nat.add ec96553_2064_1_277 ec96553_2064_1_284) ec96553_2064_1_103 ec96553_2064_1_47 ec96553_2064_1_135 (Nat.mul (nat_lit 128) ec96553_2064_1_174) (ec96553_2064_1_346 ec96553_2064_1_54 ec96553_2064_1_101 (nat_lit 851) (ec96553_2064_1_334 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) ec96553_2064_1_501)) (ec96553_2064_1_346 ec96553_2064_1_25 ec96553_2064_1_174 (nat_lit 128) (ec96553_2064_1_334 ec96553_2064_1_8 ec96553_2064_1_25 ec96553_2064_1_177 ec96553_2064_1_470)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_324 ec96553_2064_1_277 ec96553_2064_1_284 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_324 ec96553_2064_1_43 ec96553_2064_1_78 ec96553_2064_1_226 ec96553_2064_1_143 (ec96553_2064_1_346 ec96553_2064_1_22 ec96553_2064_1_185 (nat_lit 128) (ec96553_2064_1_334 ec96553_2064_1_35 ec96553_2064_1_22 ec96553_2064_1_249 ec96553_2064_1_333)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_324 ec96553_2064_1_54 ec96553_2064_1_110 (nat_lit 851) (ec96553_2064_1_339 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) ec96553_2064_1_501)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5452) ec96553_2064_1_124 ec96553_2064_1_351 (Nat.add ec96553_2064_1_286 ec96553_2064_1_457) ec96553_2064_1_43 ec96553_2064_1_78 (Nat.mul (nat_lit 128) ec96553_2064_1_215) (Nat.mul (nat_lit 851) ec96553_2064_1_145) (ec96553_2064_1_385 ec96553_2064_1_22 ec96553_2064_1_215 (nat_lit 128) (ec96553_2064_1_371 ec96553_2064_1_27 ec96553_2064_1_22 ec96553_2064_1_244 ec96553_2064_1_495)) (ec96553_2064_1_386 ec96553_2064_1_54 ec96553_2064_1_145 (nat_lit 851) (ec96553_2064_1_375 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5452)) ec96553_2064_1_515)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_2064_1_391 ec96553_2064_1_286 ec96553_2064_1_457 Bool.false Bool.false (ec96553_2064_1_381 ec96553_2064_1_265 Bool.false (nat_lit 255) (ec96553_2064_1_390 ec96553_2064_1_18 ec96553_2064_1_54 ec96553_2064_1_192 ec96553_2064_1_173 (ec96553_2064_1_375 ec96553_2064_1_10 ec96553_2064_1_18 ec96553_2064_1_152 ec96553_2064_1_508) ec96553_2064_1_522 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec96553_2064_1_18 ec96553_2064_1_253 ec96553_2064_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec96553_2064_1_18 ec96553_2064_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec96553_2064_1_426))) (ec96553_2064_1_391 ec96553_2064_1_310 ec96553_2064_1_365 Bool.false Bool.false (ec96553_2064_1_390 ec96553_2064_1_56 ec96553_2064_1_89 ec96553_2064_1_242 ec96553_2064_1_183 (ec96553_2064_1_386 ec96553_2064_1_19 ec96553_2064_1_233 (nat_lit 128) (ec96553_2064_1_375 ec96553_2064_1_71 ec96553_2064_1_19 ec96553_2064_1_306 ec96553_2064_1_372)) (ec96553_2064_1_385 ec96553_2064_1_54 ec96553_2064_1_173 (nat_lit 595) ec96553_2064_1_522) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7832) ec96553_2064_1_65 ec96553_2064_1_302 (Nat.add ec96553_2064_1_282 ec96553_2064_1_296) ec96553_2064_1_56 ec96553_2064_1_89 (Nat.mul (nat_lit 128) ec96553_2064_1_184) (Nat.mul (nat_lit 595) ec96553_2064_1_121) (ec96553_2064_1_343 ec96553_2064_1_19 ec96553_2064_1_184 (nat_lit 128) (ec96553_2064_1_335 ec96553_2064_1_26 ec96553_2064_1_19 ec96553_2064_1_247 ec96553_2064_1_330)) (ec96553_2064_1_345 ec96553_2064_1_54 ec96553_2064_1_121 (nat_lit 595) (ec96553_2064_1_326 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7832)) ec96553_2064_1_502)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_325 ec96553_2064_1_282 ec96553_2064_1_296 Bool.false Bool.false (ec96553_2064_1_344 ec96553_2064_1_260 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_325 ec96553_2064_1_57 ec96553_2064_1_89 ec96553_2064_1_196 ec96553_2064_1_155 (ec96553_2064_1_345 ec96553_2064_1_21 ec96553_2064_1_159 (nat_lit 256) (ec96553_2064_1_326 ec96553_2064_1_4 ec96553_2064_1_21 ec96553_2064_1_136 ec96553_2064_1_471)) (ec96553_2064_1_343 ec96553_2064_1_54 ec96553_2064_1_97 (nat_lit 595) (ec96553_2064_1_335 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7832)) ec96553_2064_1_502)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec96553_2064_1_67 ec96553_2064_1_356 (Nat.add ec96553_2064_1_258 ec96553_2064_1_292) ec96553_2064_1_57 ec96553_2064_1_89 (Nat.mul (nat_lit 256) ec96553_2064_1_206) (Nat.mul (nat_lit 595) ec96553_2064_1_120) (ec96553_2064_1_408 ec96553_2064_1_21 ec96553_2064_1_206 (nat_lit 256) (ec96553_2064_1_407 ec96553_2064_1_37 ec96553_2064_1_21 ec96553_2064_1_319 ec96553_2064_1_393)) (ec96553_2064_1_419 ec96553_2064_1_54 ec96553_2064_1_120 (nat_lit 595) (ec96553_2064_1_405 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec96553_2064_1_510)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_404 ec96553_2064_1_258 ec96553_2064_1_292 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_404 ec96553_2064_1_251 Bool.false (nat_lit 594) (ec96553_2064_1_415 ec96553_2064_1_253 ec96553_2064_1_54 ec96553_2064_1_170 ec96553_2064_1_122 (ec96553_2064_1_405 ec96553_2064_1_1 ec96553_2064_1_253 ec96553_2064_1_172 ec96553_2064_1_498) (ec96553_2064_1_407 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec96553_2064_1_510) ec96553_2064_1_426)) (ec96553_2064_1_415 ec96553_2064_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec96553_2064_1_253) ec96553_2064_1_223 ec96553_2064_1_213 (ec96553_2064_1_419 ec96553_2064_1_21 ec96553_2064_1_198 (nat_lit 256) (ec96553_2064_1_405 ec96553_2064_1_37 ec96553_2064_1_21 ec96553_2064_1_319 ec96553_2064_1_393)) (ec96553_2064_1_408 ec96553_2064_1_253 ec96553_2064_1_176 (nat_lit 595) (ec96553_2064_1_407 ec96553_2064_1_1 ec96553_2064_1_253 ec96553_2064_1_172 ec96553_2064_1_498)) ec96553_2064_1_182.2))))) (ec96553_2064_1_344 ec96553_2064_1_274 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec96553_2064_1_325 ec96553_2064_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_2064_1_21) ec96553_2064_1_186 ec96553_2064_1_212 (ec96553_2064_1_326 ec96553_2064_1_26 ec96553_2064_1_19 ec96553_2064_1_247 ec96553_2064_1_330) (ec96553_2064_1_343 ec96553_2064_1_21 ec96553_2064_1_156 (nat_lit 2) (ec96553_2064_1_335 ec96553_2064_1_4 ec96553_2064_1_21 ec96553_2064_1_136 ec96553_2064_1_471)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (ec96553_2064_1_381 ec96553_2064_1_359 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec96553_2064_1_378 ec96553_2064_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_2064_1_44 ec96553_2064_1_19) ec96553_2064_1_217 ec96553_2064_1_309 (ec96553_2064_1_375 ec96553_2064_1_27 ec96553_2064_1_22 ec96553_2064_1_244 ec96553_2064_1_495) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec96553_2064_1_378 ec96553_2064_1_44 ec96553_2064_1_19 ec96553_2064_1_231 ec96553_2064_1_234 (ec96553_2064_1_385 ec96553_2064_1_18 ec96553_2064_1_208 (nat_lit 2) (ec96553_2064_1_371 ec96553_2064_1_10 ec96553_2064_1_18 ec96553_2064_1_152 ec96553_2064_1_508)) (ec96553_2064_1_371 ec96553_2064_1_71 ec96553_2064_1_19 ec96553_2064_1_306 ec96553_2064_1_372)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_324 ec96553_2064_1_261 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_2064_1_22) ec96553_2064_1_25 ec96553_2064_1_199 ec96553_2064_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec96553_2064_1_324 ec96553_2064_1_22 ec96553_2064_1_199 (ec96553_2064_1_339 ec96553_2064_1_35 ec96553_2064_1_22 ec96553_2064_1_249 ec96553_2064_1_333)) (ec96553_2064_1_339 ec96553_2064_1_8 ec96553_2064_1_25 ec96553_2064_1_177 ec96553_2064_1_470) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 100)))))

theorem ec96553_2064_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_435 (Nat.add ec96553_2064_1_189 ec96553_2064_1_221) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_435 ec96553_2064_1_103 ec96553_2064_1_47 ec96553_2064_1_189 ec96553_2064_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec96553_2064_1_435 ec96553_2064_1_78 ec96553_2064_1_189 (ec96553_2064_1_440 ec96553_2064_1_54 ec96553_2064_1_138 (nat_lit 851) (ec96553_2064_1_437 ec96553_2064_1_8 ec96553_2064_1_54 ec96553_2064_1_349 ec96553_2064_1_504))) (ec96553_2064_1_440 ec96553_2064_1_25 ec96553_2064_1_199 (nat_lit 128) (ec96553_2064_1_437 ec96553_2064_1_35 ec96553_2064_1_25 ec96553_2064_1_366 ec96553_2064_1_436)) ec96553_2064_1_528

theorem ec96553_2064_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_435 ec96553_2064_1_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_435 (Nat.add ec96553_2064_1_291 ec96553_2064_1_271) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_435 ec96553_2064_1_291 ec96553_2064_1_271 Bool.false Bool.false ec96553_2064_1_530

theorem ec96553_2064_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_435 (Nat.add ec96553_2064_1_291 ec96553_2064_1_271) (Bool.or Bool.false Bool.false) :=
  ec96553_2064_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_435 ec96553_2064_1_257 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_435 ec96553_2064_1_25 ec96553_2064_1_317 ec96553_2064_1_185 ec96553_2064_1_110 (ec96553_2064_1_433 ec96553_2064_1_35 ec96553_2064_1_25 ec96553_2064_1_366 ec96553_2064_1_436) (ec96553_2064_1_437 (nat_lit 1) ec96553_2064_1_317 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) ec96553_2064_1_518) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec96553_2064_1_312 Bool.false (nat_lit 1) (nat_lit 100) ec96553_2064_1_428)))

theorem ec96553_2064_1_536 :
    @LE.le.{0} Real Real.instLE ec96553_2064_1_103 ec96553_2064_1_322 :=
  ec96553_2064_1_100 ec96553_2064_1_429 (Nat.add ec96553_2064_1_291 ec96553_2064_1_271) ec96553_2064_1_103 ec96553_2064_1_322 (Nat.mul (nat_lit 851) ec96553_2064_1_174) (Nat.mul (nat_lit 128) ec96553_2064_1_101) (ec96553_2064_1_439 ec96553_2064_1_54 ec96553_2064_1_174 (nat_lit 851) (ec96553_2064_1_433 ec96553_2064_1_8 ec96553_2064_1_54 ec96553_2064_1_349 ec96553_2064_1_504)) (ec96553_2064_1_439 ec96553_2064_1_317 ec96553_2064_1_101 (nat_lit 128) (ec96553_2064_1_433 (nat_lit 1) ec96553_2064_1_317 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) ec96553_2064_1_518)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec96553_2064_1_533

theorem ec96553_2064_1_538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_480 g) (Nat.add ec96553_2064_1_143 ec96553_2064_1_203) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_2064_1_480 g) ec96553_2064_1_103 ec96553_2064_1_322 ec96553_2064_1_143 ec96553_2064_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_2064_1_480 g) ec96553_2064_1_78 ec96553_2064_1_143 (ec96553_2064_1_485 g ec96553_2064_1_54 ec96553_2064_1_110 (nat_lit 851) (ec96553_2064_1_484 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_526 g)))) (ec96553_2064_1_485 g ec96553_2064_1_317 ec96553_2064_1_138 (nat_lit 128) (ec96553_2064_1_484 g ec96553_2064_1_8 ec96553_2064_1_317 ec96553_2064_1_177 (ec96553_2064_1_519 g))) ec96553_2064_1_536

theorem ec96553_2064_1_539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_480 g) ec96553_2064_1_283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_480 g) (Nat.add ec96553_2064_1_263 ec96553_2064_1_283) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_480 g) ec96553_2064_1_263 ec96553_2064_1_283 Bool.false Bool.true (ec96553_2064_1_538 g)

variable (T : ℕ)

/-- Full Taylor depth. -/
def depth : ℕ := J g.scale.rho T

/-- Output Taylor depth. -/
def shallow : ℕ := ⌊g.scale.rho * T⌋₊

abbrev Col := Mon g.σ (g.shallow T)
abbrev Deep := Mon g.σ (g.depth T)

lemma shallow_le : g.shallow T ≤ g.depth T := by
  apply Nat.floor_mono
  have := g.rho_pos
  gcongr
  exact le_mul_of_one_le_left this.le (by norm_num)

/-- Restricted columns include in deep ones. -/
def inc (c : g.Col T) : g.Deep T := ⟨c.val, c.le.trans (g.shallow_le T)⟩

lemma depth_le : (g.depth T : ℝ) ≤ 2 * g.scale.rho * T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.J_le g.rho_pos.le T

@[reducible] noncomputable def ec96553_3747_1_1 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_44

@[reducible] noncomputable def ec96553_3747_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec96553_3747_1_46

@[reducible] noncomputable def ec96553_3747_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_6

@[reducible] noncomputable def ec96553_3747_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_3747_1_37

@[reducible] noncomputable def ec96553_3747_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_39

@[reducible] noncomputable def ec96553_3747_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_80

@[reducible] noncomputable def ec96553_3747_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec96553_3747_1_50

@[reducible] noncomputable def ec96553_3747_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec96553_3747_1_75

@[reducible] noncomputable def ec96553_3747_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec96553_3747_1_78

@[reducible] noncomputable def ec96553_3747_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_72

@[reducible] noncomputable def ec96553_3747_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_21

@[reducible] noncomputable def ec96553_3747_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_60

@[reducible] noncomputable def ec96553_3747_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_3747_1_24

@[reducible] noncomputable def ec96553_3747_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec96553_3747_1_7

@[reducible] noncomputable def ec96553_3747_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_120

@[reducible] noncomputable def ec96553_3747_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_137

@[reducible] noncomputable def ec96553_3747_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_102

@[reducible] noncomputable def ec96553_3747_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_112

@[reducible] noncomputable def ec96553_3747_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_118

@[reducible] noncomputable def ec96553_3747_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_112

@[reducible] noncomputable def ec96553_3747_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_120

@[reducible] noncomputable def ec96553_3747_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_118

@[reducible] noncomputable def ec96553_3747_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_136

@[reducible] noncomputable def ec96553_3747_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_136

@[reducible] noncomputable def ec96553_3747_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_137

@[reducible] noncomputable def ec96553_3747_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_102

@[reducible] noncomputable def ec96553_3747_1_167 :
    Nat :=
  ec96553_3747_1_140 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_103

@[reducible] noncomputable def ec96553_3747_1_171 :
    Nat :=
  ec96553_3747_1_150 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_101

@[reducible] noncomputable def ec96553_3747_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_129

@[reducible] noncomputable def ec96553_3747_1_176 :
    Nat :=
  ec96553_3747_1_152 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_177 :
    Nat :=
  ec96553_3747_1_156 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_114

@[reducible] noncomputable def ec96553_3747_1_179 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_131

@[reducible] noncomputable def ec96553_3747_1_182 :
    Nat :=
  ec96553_3747_1_153 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_183 :
    Nat :=
  ec96553_3747_1_151 (nat_lit 1)

theorem ec96553_3747_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_115

@[reducible] noncomputable def ec96553_3747_1_187 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_104

theorem ec96553_3747_1_189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_190 :
    Nat :=
  ec96553_3747_1_157 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_104

@[reducible] noncomputable def ec96553_3747_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_133

@[reducible] noncomputable def ec96553_3747_1_196 :
    Nat :=
  ec96553_3747_1_143 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_199 :
    Nat :=
  ec96553_3747_1_166 (nat_lit 1)

theorem ec96553_3747_1_200 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec96553_3747_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_202 :
    Nat :=
  ec96553_3747_1_141 (nat_lit 1)

theorem ec96553_3747_1_203 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 s ec96553_3747_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_205 :
    Nat :=
  ec96553_3747_1_161 (nat_lit 1)

theorem ec96553_3747_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec96553_3747_1_119

@[reducible] noncomputable def ec96553_3747_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_173

@[reducible] noncomputable def ec96553_3747_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_207

@[reducible] noncomputable def ec96553_3747_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_207

@[reducible] noncomputable def ec96553_3747_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_173

theorem ec96553_3747_1_227 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 s ec96553_3747_1_173 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec96553_3747_1_173

@[reducible] noncomputable def ec96553_3747_1_230 :
    Nat :=
  ec96553_3747_1_152 ec96553_3747_1_50

@[reducible] noncomputable def ec96553_3747_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_169

@[reducible] noncomputable def ec96553_3747_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_178

@[reducible] noncomputable def ec96553_3747_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec96553_3747_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def ec96553_3747_1_235 :
    Nat :=
  ec96553_3747_1_218 (nat_lit 1)

theorem ec96553_3747_1_236 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec96553_3747_1_173

theorem ec96553_3747_1_237 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec96553_3747_1_173 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec96553_3747_1_173

@[reducible] noncomputable def ec96553_3747_1_238 :
    Nat :=
  ec96553_3747_1_209 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_239 :
    Nat :=
  ec96553_3747_1_157 ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_186

@[reducible] noncomputable def ec96553_3747_1_241 :
    Nat :=
  ec96553_3747_1_139 ec96553_3747_1_78

@[reducible] noncomputable def ec96553_3747_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_172

@[reducible] noncomputable def ec96553_3747_1_243 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_167

@[reducible] noncomputable def ec96553_3747_1_244 :
    Nat :=
  ec96553_3747_1_153 ec96553_3747_1_24

@[reducible] noncomputable def ec96553_3747_1_245 :
    Nat :=
  ec96553_3747_1_140 ec96553_3747_1_7

@[reducible] noncomputable def ec96553_3747_1_247 :
    Nat :=
  ec96553_3747_1_220 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_194

@[reducible] noncomputable def ec96553_3747_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_195

@[reducible] noncomputable def ec96553_3747_1_250 :
    Nat :=
  ec96553_3747_1_151 ec96553_3747_1_78

@[reducible] noncomputable def ec96553_3747_1_251 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_205

@[reducible] noncomputable def ec96553_3747_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_175

@[reducible] noncomputable def ec96553_3747_1_253 :
    Nat :=
  ec96553_3747_1_150 ec96553_3747_1_37

@[reducible] noncomputable def ec96553_3747_1_255 :
    Nat :=
  ec96553_3747_1_145 ec96553_3747_1_37

@[reducible] noncomputable def ec96553_3747_1_258 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_196

@[reducible] noncomputable def ec96553_3747_1_260 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_194 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_194) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_194

theorem ec96553_3747_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec96553_3747_1_173

theorem ec96553_3747_1_262 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec96553_3747_1_173

@[reducible] noncomputable def ec96553_3747_1_263 :
    Nat :=
  ec96553_3747_1_149 ec96553_3747_1_50

@[reducible] noncomputable def ec96553_3747_1_264 :
    Nat :=
  ec96553_3747_1_211 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173

@[reducible] noncomputable def ec96553_3747_1_267 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_182

@[reducible] noncomputable def ec96553_3747_1_268 :
    Nat :=
  ec96553_3747_1_143 ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_269 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_202

@[reducible] noncomputable def ec96553_3747_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_180

@[reducible] noncomputable def ec96553_3747_1_272 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec96553_3747_1_177

@[reducible] noncomputable def ec96553_3747_1_274 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_199

@[reducible] noncomputable def ec96553_3747_1_276 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_176

@[reducible] noncomputable def ec96553_3747_1_277 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_196

@[reducible] noncomputable def ec96553_3747_1_278 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_190

@[reducible] noncomputable def ec96553_3747_1_281 :
    Nat :=
  ec96553_3747_1_141 ec96553_3747_1_46

@[reducible] noncomputable def ec96553_3747_1_287 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_268

@[reducible] noncomputable def ec96553_3747_1_292 :
    Nat :=
  ec96553_3747_1_220 ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_293 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_264

@[reducible] noncomputable def ec96553_3747_1_297 :
    Nat :=
  ec96553_3747_1_211 ec96553_3747_1_75

@[reducible] noncomputable def ec96553_3747_1_300 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_235

@[reducible] noncomputable def ec96553_3747_1_301 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_250

@[reducible] noncomputable def ec96553_3747_1_303 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_230

@[reducible] noncomputable def ec96553_3747_1_305 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_241

@[reducible] noncomputable def ec96553_3747_1_312 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_247

@[reducible] noncomputable def ec96553_3747_1_314 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_253

@[reducible] noncomputable def ec96553_3747_1_315 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_268

@[reducible] noncomputable def ec96553_3747_1_316 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_3747_1_255

@[reducible] noncomputable def ec96553_3747_1_323 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_281

@[reducible] noncomputable def ec96553_3747_1_324 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_239

@[reducible] noncomputable def ec96553_3747_1_325 :
    Nat :=
  ec96553_3747_1_209 ec96553_3747_1_16

@[reducible] noncomputable def ec96553_3747_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec96553_3747_1_269

@[reducible] noncomputable def ec96553_3747_1_329 :
    Nat → Nat :=
  Nat.add ec96553_3747_1_325

@[reducible] noncomputable def ec96553_3747_1_334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec96553_3747_1_243

@[reducible] noncomputable def ec96553_3747_1_337 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_258

@[reducible] noncomputable def ec96553_3747_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec96553_3747_1_267

@[reducible] noncomputable def ec96553_3747_1_346 :
    Nat :=
  ec96553_3747_1_209 ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_347 :
    Nat :=
  ec96553_3747_1_211 ec96553_3747_1_119

@[reducible] noncomputable def ec96553_3747_1_348 :
    Nat :=
  ec96553_3747_1_220 ec96553_3747_1_105

@[reducible] noncomputable def ec96553_3747_1_359 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_292

@[reducible] noncomputable def ec96553_3747_1_361 :
    Nat :=
  ec96553_3747_1_218 ec96553_3747_1_119

@[reducible] noncomputable def ec96553_3747_1_373 :
    Nat :=
  ec96553_3747_1_51 ec96553_3747_1_301

@[reducible] noncomputable def ec96553_3747_1_377 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_314

@[reducible] noncomputable def ec96553_3747_1_378 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_287

@[reducible] noncomputable def ec96553_3747_1_379 :
    Nat → Nat :=
  Nat.add ec96553_3747_1_359

@[reducible] noncomputable def ec96553_3747_1_380 :
    Nat :=
  ec96553_3747_1_51 ec96553_3747_1_293

@[reducible] noncomputable def ec96553_3747_1_388 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_348

@[reducible] noncomputable def ec96553_3747_1_391 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_347

@[reducible] noncomputable def ec96553_3747_1_401 :
    Nat → Nat :=
  Nat.add ec96553_3747_1_388

@[reducible] noncomputable def ec96553_3747_1_430 :
    Nat :=
  Nat.add ec96553_3747_1_324 ec96553_3747_1_196

@[reducible] noncomputable def ec96553_3747_1_433 :
    Nat :=
  Nat.add ec96553_3747_1_305 ec96553_3747_1_183

@[reducible] noncomputable def ec96553_3747_1_434 :
    Nat :=
  Nat.add ec96553_3747_1_190 ec96553_3747_1_315

@[reducible] noncomputable def ec96553_3747_1_438 :
    Nat :=
  Nat.add ec96553_3747_1_251 ec96553_3747_1_245

@[reducible] noncomputable def ec96553_3747_1_442 :
    Nat :=
  Nat.add ec96553_3747_1_272 ec96553_3747_1_244

@[reducible] noncomputable def ec96553_3747_1_444 :
    Nat :=
  Nat.add ec96553_3747_1_316 ec96553_3747_1_171

@[reducible] noncomputable def ec96553_3747_1_445 :
    Nat :=
  Nat.add ec96553_3747_1_278 ec96553_3747_1_268

@[reducible] noncomputable def ec96553_3747_1_446 :
    Nat :=
  Nat.add ec96553_3747_1_239 ec96553_3747_1_277

@[reducible] noncomputable def ec96553_3747_1_448 :
    Nat :=
  Nat.add ec96553_3747_1_263 ec96553_3747_1_276

@[reducible] noncomputable def ec96553_3747_1_471 :
    Nat :=
  Nat.add ec96553_3747_1_274 ec96553_3747_1_323

@[reducible] noncomputable def ec96553_3747_1_474 :
    Nat :=
  ec96553_3747_1_329 ec96553_3747_1_238

@[reducible] noncomputable def ec96553_3747_1_505 :
    Nat :=
  Nat.add ec96553_3747_1_300 ec96553_3747_1_361

@[reducible] noncomputable def ec96553_3747_1_511 :
    Nat :=
  ec96553_3747_1_329 ec96553_3747_1_346

@[reducible] noncomputable def ec96553_3747_1_516 :
    Nat :=
  Nat.add ec96553_3747_1_346 ec96553_3747_1_325

@[reducible] noncomputable def ec96553_3747_1_569 :
    Nat :=
  Nat.add ec96553_3747_1_287 ec96553_3747_1_446

@[reducible] noncomputable def ec96553_3747_1_607 :
    Nat :=
  Nat.add ec96553_3747_1_511 ec96553_3747_1_247

@[reducible] noncomputable def ec96553_3747_1_612 :
    Nat :=
  Nat.add ec96553_3747_1_516 ec96553_3747_1_247

@[reducible] noncomputable def ec96553_3747_1_614 :
    Nat :=
  Nat.add ec96553_3747_1_474 ec96553_3747_1_348

@[reducible] noncomputable def ec96553_3747_1_632 :
    Nat :=
  Nat.add ec96553_3747_1_505 ec96553_3747_1_297

@[reducible] noncomputable def ec96553_3747_1_728 :
    Nat :=
  Nat.add ec96553_3747_1_312 ec96553_3747_1_614

@[reducible] noncomputable def ec96553_3747_1_757 :
    Nat :=
  ec96553_3747_1_379 ec96553_3747_1_612

@[reducible] noncomputable def ec96553_3747_1_776 :
    Nat :=
  ec96553_3747_1_401 ec96553_3747_1_607

@[reducible] noncomputable def ec96553_3747_1_783 :
    Nat :=
  Nat.add ec96553_3747_1_391 ec96553_3747_1_632

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


