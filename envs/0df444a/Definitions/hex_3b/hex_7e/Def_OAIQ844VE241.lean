-- Prove2me | Definitions.hex_3b.hex_7e.Def_OAIQ844VE241
-- name    : OAIQ844VE241
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:56:09.386484+00:00
-- url     : https://prove2.me/theorems/3b7ef21a-ac73-5794-a185-c6796dff2dd0
-- title:
--   Definitions bundle OAIQ844VE241 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 537 declarations of OpenAI's Lean: 146 definitions and 391 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1093`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1274`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1303`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1352`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1366`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1379`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1384`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1427`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1438` and 106 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE226` and `OAIQ844VE227` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE254`, `OAIQ844VE255` and `OAIQ844VE256`.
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
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226
import Definitions.hex_eb.hex_cf.Def_OAIQ844VE227

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_798 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796

@[reducible] noncomputable def ec96553_3747_1_802 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796

@[reducible] noncomputable def ec96553_3747_1_806 :
    Nat :=
  ec96553_3747_1_802 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_818 :
    Nat :=
  ec96553_3747_1_798 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_833 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_21

@[reducible] noncomputable def ec96553_3747_1_847 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_818

@[reducible] noncomputable def ec96553_3747_1_849 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_21

@[reducible] noncomputable def ec96553_3747_1_866 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_131

@[reducible] noncomputable def ec96553_3747_1_883 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_131

@[reducible] noncomputable def ec96553_3747_1_886 :
    Nat :=
  ec96553_3747_1_12 ec96553_3747_1_847

@[reducible] noncomputable def ec96553_3747_1_895 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_180

@[reducible] noncomputable def ec96553_3747_1_897 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_180

@[reducible] noncomputable def ec96553_3747_1_898 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_883

@[reducible] noncomputable def ec96553_3747_1_902 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_866

@[reducible] noncomputable def ec96553_3747_1_937 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_271

@[reducible] noncomputable def ec96553_3747_1_942 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_271

@[reducible] noncomputable def ec96553_3747_1_957 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_298

@[reducible] noncomputable def ec96553_3747_1_959 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_298

@[reducible] noncomputable def ec96553_3747_1_987 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_356

@[reducible] noncomputable def ec96553_3747_1_989 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_356

@[reducible] noncomputable def ec96553_3747_1_1030 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_398

@[reducible] noncomputable def ec96553_3747_1_1034 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_398

@[reducible] noncomputable def ec96553_3747_1_1065 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1030

@[reducible] noncomputable def ec96553_3747_1_1066 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_408

@[reducible] noncomputable def ec96553_3747_1_1069 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1034

@[reducible] noncomputable def ec96553_3747_1_1071 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_408

@[reducible] noncomputable def ec96553_3747_1_1092 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_449

@[reducible] noncomputable def ec96553_3747_1_1093 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_449

@[reducible] noncomputable def ec96553_3747_1_1129 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_459

@[reducible] noncomputable def ec96553_3747_1_1132 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_459

@[reducible] noncomputable def ec96553_3747_1_1158 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_499

@[reducible] noncomputable def ec96553_3747_1_1163 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_499

@[reducible] noncomputable def ec96553_3747_1_1169 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_520

@[reducible] noncomputable def ec96553_3747_1_1173 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_3747_1_1158

@[reducible] noncomputable def ec96553_3747_1_1177 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_520

@[reducible] noncomputable def ec96553_3747_1_1179 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1158

@[reducible] noncomputable def ec96553_3747_1_1198 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_536

@[reducible] noncomputable def ec96553_3747_1_1201 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_536

@[reducible] noncomputable def ec96553_3747_1_1237 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_547

@[reducible] noncomputable def ec96553_3747_1_1245 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_547

@[reducible] noncomputable def ec96553_3747_1_1256 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_565

@[reducible] noncomputable def ec96553_3747_1_1274 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_565

@[reducible] noncomputable def ec96553_3747_1_1283 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_601

@[reducible] noncomputable def ec96553_3747_1_1297 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_601

@[reducible] noncomputable def ec96553_3747_1_1303 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1297

@[reducible] noncomputable def ec96553_3747_1_1307 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_615

@[reducible] noncomputable def ec96553_3747_1_1309 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1283

@[reducible] noncomputable def ec96553_3747_1_1315 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_615

@[reducible] noncomputable def ec96553_3747_1_1329 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_634

@[reducible] noncomputable def ec96553_3747_1_1341 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_634

@[reducible] noncomputable def ec96553_3747_1_1352 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_650

@[reducible] noncomputable def ec96553_3747_1_1366 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_650

@[reducible] noncomputable def ec96553_3747_1_1379 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_669

@[reducible] noncomputable def ec96553_3747_1_1384 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_669

@[reducible] noncomputable def ec96553_3747_1_1394 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_698

@[reducible] noncomputable def ec96553_3747_1_1398 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_698

@[reducible] noncomputable def ec96553_3747_1_1424 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_711

@[reducible] noncomputable def ec96553_3747_1_1427 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_711

@[reducible] noncomputable def ec96553_3747_1_1435 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_724

@[reducible] noncomputable def ec96553_3747_1_1438 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_1427

@[reducible] noncomputable def ec96553_3747_1_1442 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_724

@[reducible] noncomputable def ec96553_3747_1_1449 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_745

@[reducible] noncomputable def ec96553_3747_1_1458 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_745

@[reducible] noncomputable def ec96553_3747_1_1465 :
    Nat :=
  ec96553_3747_1_798 ec96553_3747_1_764

@[reducible] noncomputable def ec96553_3747_1_1478 :
    Nat :=
  ec96553_3747_1_802 ec96553_3747_1_764

@[reducible] noncomputable def ec96553_3747_1_1554 :
    Nat :=
  Nat.add ec96553_3747_1_806 ec96553_3747_1_883

@[reducible] noncomputable def ec96553_3747_1_1578 :
    Nat :=
  ec96553_3747_1_12 ec96553_3747_1_1554

@[reducible] noncomputable def ec96553_3747_1_1610 :
    Nat :=
  Nat.add ec96553_3747_1_959 ec96553_3747_1_942

@[reducible] noncomputable def ec96553_3747_1_1620 :
    Nat :=
  ec96553_3747_1_42 ec96553_3747_1_1610

@[reducible] noncomputable def ec96553_3747_1_1628 :
    Nat :=
  Nat.add ec96553_3747_1_902 ec96553_3747_1_1069

@[reducible] noncomputable def ec96553_3747_1_1645 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 554)) ec96553_3747_1_1628

@[reducible] noncomputable def ec96553_3747_1_1663 :
    Nat :=
  Nat.add ec96553_3747_1_1065 ec96553_3747_1_989

@[reducible] noncomputable def ec96553_3747_1_1670 :
    Nat :=
  Nat.add ec96553_3747_1_937 ec96553_3747_1_1163

@[reducible] noncomputable def ec96553_3747_1_1673 :
    Nat :=
  ec96553_3747_1_42 ec96553_3747_1_1663

@[reducible] noncomputable def ec96553_3747_1_1680 :
    Nat :=
  ec96553_3747_1_42 ec96553_3747_1_1670

@[reducible] noncomputable def ec96553_3747_1_1691 :
    Nat :=
  Nat.add ec96553_3747_1_866 ec96553_3747_1_1297

@[reducible] noncomputable def ec96553_3747_1_1696 :
    Nat :=
  Nat.add ec96553_3747_1_1092 ec96553_3747_1_1132

@[reducible] noncomputable def ec96553_3747_1_1697 :
    Nat :=
  Nat.add ec96553_3747_1_833 ec96553_3747_1_1329

@[reducible] noncomputable def ec96553_3747_1_1709 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 141695)) ec96553_3747_1_1691

@[reducible] noncomputable def ec96553_3747_1_1745 :
    Nat :=
  Nat.add ec96553_3747_1_1177 ec96553_3747_1_1129

@[reducible] noncomputable def ec96553_3747_1_1754 :
    Nat :=
  Nat.add ec96553_3747_1_1309 ec96553_3747_1_987

@[reducible] noncomputable def ec96553_3747_1_1770 :
    Nat :=
  Nat.add ec96553_3747_1_1398 ec96553_3747_1_898

@[reducible] noncomputable def ec96553_3747_1_1780 :
    Nat :=
  Nat.add ec96553_3747_1_1173 ec96553_3747_1_1201

@[reducible] noncomputable def ec96553_3747_1_1789 :
    Nat :=
  Nat.add ec96553_3747_1_1237 ec96553_3747_1_1169

@[reducible] noncomputable def ec96553_3747_1_1797 :
    Nat :=
  Nat.add ec96553_3747_1_1179 ec96553_3747_1_1245

@[reducible] noncomputable def ec96553_3747_1_1804 :
    Nat :=
  ec96553_3747_1_43 ec96553_3747_1_1780

@[reducible] noncomputable def ec96553_3747_1_1817 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1797

@[reducible] noncomputable def ec96553_3747_1_1818 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1789

@[reducible] noncomputable def ec96553_3747_1_1824 :
    Nat :=
  Nat.add ec96553_3747_1_1478 ec96553_3747_1_895

@[reducible] noncomputable def ec96553_3747_1_1833 :
    Nat :=
  Nat.add ec96553_3747_1_1394 ec96553_3747_1_1071

@[reducible] noncomputable def ec96553_3747_1_1837 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1824

@[reducible] noncomputable def ec96553_3747_1_1843 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1833

theorem ec96553_3747_1_1846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_105 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_185 (ec96553_3747_1_1809 g T)

theorem ec96553_3747_1_1847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T) ec96553_3747_1_105 (ec96553_3747_1_1809 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_203 (ec96553_3747_1_1809 g T)

theorem ec96553_3747_1_1849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_105 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_206 (ec96553_3747_1_1809 g T)

@[reducible] noncomputable def ec96553_3747_1_1854 :
    Nat :=
  Nat.add ec96553_3747_1_1274 ec96553_3747_1_1297

@[reducible] noncomputable def ec96553_3747_1_1871 :
    Nat :=
  Nat.add ec96553_3747_1_1256 ec96553_3747_1_1307

@[reducible] noncomputable def ec96553_3747_1_1880 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1871

@[reducible] noncomputable def ec96553_3747_1_1894 :
    Nat :=
  Nat.add ec96553_3747_1_1198 ec96553_3747_1_1424

@[reducible] noncomputable def ec96553_3747_1_1898 :
    Nat :=
  Nat.add ec96553_3747_1_1163 ec96553_3747_1_1449

@[reducible] noncomputable def ec96553_3747_1_1900 :
    Nat :=
  Nat.add ec96553_3747_1_1315 ec96553_3747_1_1366

@[reducible] noncomputable def ec96553_3747_1_1907 :
    Nat :=
  ec96553_3747_1_43 ec96553_3747_1_1894

@[reducible] noncomputable def ec96553_3747_1_1923 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1900

@[reducible] noncomputable def ec96553_3747_1_1925 :
    Nat :=
  Nat.add ec96553_3747_1_1384 ec96553_3747_1_1341

@[reducible] noncomputable def ec96553_3747_1_1935 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1925

@[reducible] noncomputable def ec96553_3747_1_1944 :
    Nat :=
  Nat.add ec96553_3747_1_1458 ec96553_3747_1_1303

@[reducible] noncomputable def ec96553_3747_1_1947 :
    Nat :=
  Nat.add ec96553_3747_1_1438 ec96553_3747_1_1352

@[reducible] noncomputable def ec96553_3747_1_1951 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1944

@[reducible] noncomputable def ec96553_3747_1_1952 :
    Nat :=
  Nat.add ec96553_3747_1_1435 ec96553_3747_1_1379

theorem ec96553_3747_1_1957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_699 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec96553_3747_1_699 g) (ec96553_3747_1_570 g) (ec96553_3747_1_1592 g)

@[reducible] noncomputable def ec96553_3747_1_1958 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1947

@[reducible] noncomputable def ec96553_3747_1_1960 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_1952

theorem ec96553_3747_1_1966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_639 g) ec96553_3747_1_16 (ec96553_3747_1_421 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_733 g ec96553_3747_1_16 (ec96553_3747_1_83 g) (ec96553_3747_1_421 g) (ec96553_3747_1_1615 g)

theorem ec96553_3747_1_2027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 1) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec96553_3747_1_1084 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec96553_3747_1_691 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_3747_1_1084 g) (ec96553_3747_1_691 g) Bool.false (nat_lit 1) (nat_lit 1) (ec96553_3747_1_1369 g)

@[reducible] noncomputable def ec96553_3747_1_2029 :
    Nat :=
  Nat.add ec96553_3747_1_1745 ec96553_3747_1_849

@[reducible] noncomputable def ec96553_3747_1_2038 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2029

@[reducible] noncomputable def ec96553_3747_1_2058 :
    Nat :=
  Nat.add ec96553_3747_1_897 ec96553_3747_1_1770

@[reducible] noncomputable def ec96553_3747_1_2059 :
    Nat :=
  Nat.add ec96553_3747_1_1066 ec96553_3747_1_1696

@[reducible] noncomputable def ec96553_3747_1_2065 :
    Nat :=
  Nat.add ec96553_3747_1_1754 ec96553_3747_1_957

@[reducible] noncomputable def ec96553_3747_1_2066 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2059

@[reducible] noncomputable def ec96553_3747_1_2067 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2058

@[reducible] noncomputable def ec96553_3747_1_2071 :
    Nat :=
  ec96553_3747_1_42 ec96553_3747_1_2065

@[reducible] noncomputable def ec96553_3747_1_2106 :
    Nat :=
  Nat.add ec96553_3747_1_886 ec96553_3747_1_1907

@[reducible] noncomputable def ec96553_3747_1_2113 :
    Nat :=
  Nat.add ec96553_3747_1_1093 ec96553_3747_1_1854

@[reducible] noncomputable def ec96553_3747_1_2120 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2113

@[reducible] noncomputable def ec96553_3747_1_2136 :
    Nat :=
  Nat.add ec96553_3747_1_1697 ec96553_3747_1_1465

@[reducible] noncomputable def ec96553_3747_1_2146 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2136

@[reducible] noncomputable def ec96553_3747_1_2184 :
    Nat :=
  Nat.add ec96553_3747_1_1442 ec96553_3747_1_1898

@[reducible] noncomputable def ec96553_3747_1_2189 :
    Nat :=
  ec96553_3747_1_27 ec96553_3747_1_2184

@[reducible] noncomputable def ec96553_3747_1_2253 :
    Nat :=
  Nat.add ec96553_3747_1_1804 ec96553_3747_1_1817

theorem ec96553_3747_1_2255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1486 g) ec96553_3747_1_16 (ec96553_3747_1_980 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_189 (ec96553_3747_1_1486 g) ec96553_3747_1_16 (ec96553_3747_1_622 g) (ec96553_3747_1_980 g) (ec96553_3747_1_1549 g)

@[reducible] noncomputable def ec96553_3747_1_2259 :
    Nat :=
  Nat.add ec96553_3747_1_1709 ec96553_3747_1_1923

@[reducible] noncomputable def ec96553_3747_1_2269 :
    Nat :=
  Nat.add ec96553_3747_1_1620 ec96553_3747_1_2071

@[reducible] noncomputable def ec96553_3747_1_2274 :
    Nat :=
  Nat.add ec96553_3747_1_1645 ec96553_3747_1_2106

@[reducible] noncomputable def ec96553_3747_1_2279 :
    Nat :=
  Nat.add ec96553_3747_1_1935 ec96553_3747_1_1958

theorem ec96553_3747_1_2280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1601 g) ec96553_3747_1_16 (ec96553_3747_1_1159 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_189 (ec96553_3747_1_1601 g) ec96553_3747_1_16 (ec96553_3747_1_699 g) (ec96553_3747_1_1159 g) (ec96553_3747_1_1626 g)

@[reducible] noncomputable def ec96553_3747_1_2287 :
    Nat :=
  Nat.add ec96553_3747_1_1843 ec96553_3747_1_2067

@[reducible] noncomputable def ec96553_3747_1_2290 :
    Nat :=
  Nat.add ec96553_3747_1_1960 ec96553_3747_1_1951

@[reducible] noncomputable def ec96553_3747_1_2319 :
    Nat :=
  Nat.add ec96553_3747_1_1680 ec96553_3747_1_2189

theorem ec96553_3747_1_2331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_371 g T (ec96553_3747_1_699 g) (ec96553_3747_1_570 g) (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) (ec96553_3747_1_953 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec96553_3747_1_762 g T)) (ec96553_3747_1_1592 g)

@[reducible] noncomputable def ec96553_3747_1_2335 :
    Nat :=
  Nat.add ec96553_3747_1_1578 ec96553_3747_1_2253

@[reducible] noncomputable def ec96553_3747_1_2348 :
    Nat :=
  Nat.add ec96553_3747_1_2120 ec96553_3747_1_2066

@[reducible] noncomputable def ec96553_3747_1_2349 :
    Nat :=
  Nat.add ec96553_3747_1_2146 ec96553_3747_1_2038

theorem ec96553_3747_1_2365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_1809 g T) ec96553_3747_1_16 (ec96553_3747_1_1024 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_189 (ec96553_3747_1_1809 g T) ec96553_3747_1_16 (ec96553_3747_1_1331 g T) (ec96553_3747_1_1024 g T) (ec96553_3747_1_1847 g T)

@[reducible] noncomputable def ec96553_3747_1_2373 :
    Nat :=
  Nat.add ec96553_3747_1_1880 ec96553_3747_1_2259

@[reducible] noncomputable def ec96553_3747_1_2378 :
    Nat :=
  Nat.add ec96553_3747_1_1837 ec96553_3747_1_2269

theorem ec96553_3747_1_2393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_762 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) (ec96553_3747_1_2331 g T)

@[reducible] noncomputable def ec96553_3747_1_2395 :
    Nat :=
  Nat.add ec96553_3747_1_1673 ec96553_3747_1_2319

@[reducible] noncomputable def ec96553_3747_1_2434 :
    Nat :=
  Nat.add ec96553_3747_1_1818 ec96553_3747_1_2349

@[reducible] noncomputable def ec96553_3747_1_2466 :
    Nat :=
  Nat.add ec96553_3747_1_2279 ec96553_3747_1_2290

@[reducible] noncomputable def ec96553_3747_1_2484 :
    Nat :=
  Nat.add ec96553_3747_1_2274 ec96553_3747_1_2335

@[reducible] noncomputable def ec96553_3747_1_2494 :
    Nat :=
  Nat.add ec96553_3747_1_2348 ec96553_3747_1_2287

@[reducible] noncomputable def ec96553_3747_1_2551 :
    Nat :=
  Nat.add ec96553_3747_1_2378 ec96553_3747_1_2395

theorem ec96553_3747_1_2565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)

theorem ec96553_3747_1_2571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec96553_3747_1_384 g a) (ec96553_3747_1_585 g T) (ec96553_3747_1_219 g T) (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec96553_3747_1_477 g a (ec96553_3747_1_585 g T)) (ec96553_3747_1_800 g T a) (ec96553_3747_1_1010 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec96553_3747_1_384 g a) (ec96553_3747_1_585 g T) (ec96553_3747_1_542 g a) (ec96553_3747_1_703 g T) (ec96553_3747_1_1010 g T a) (ec96553_3747_1_403 g a) (ec96553_3747_1_598 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec96553_3747_1_384 g a) ec96553_3747_1_164 (ec96553_3747_1_703 g T) (ec96553_3747_1_703 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec96553_3747_1_703 g T)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec96553_3747_1_585 g T) (ec96553_3747_1_384 g a) (ec96553_3747_1_703 g T) (ec96553_3747_1_542 g a) (ec96553_3747_1_1010 g T a) (ec96553_3747_1_598 g T) (ec96553_3747_1_403 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec96553_3747_1_384 g a) (ec96553_3747_1_703 g T) ec96553_3747_1_164 (ec96553_3747_1_703 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec96553_3747_1_703 g T))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec96553_3747_1_384 g a) (nat_lit 2) (ec96553_3747_1_159 g T) (ec96553_3747_1_541 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec96553_3747_1_541 g T a))) (ec96553_3747_1_1096 g T)

@[reducible] noncomputable def ec96553_3747_1_2600 :
    Nat :=
  Nat.add ec96553_3747_1_2373 ec96553_3747_1_2466

theorem ec96553_3747_1_2613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)

theorem ec96553_3747_1_2614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)

theorem ec96553_3747_1_2615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)

theorem ec96553_3747_1_2617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)

theorem ec96553_3747_1_2618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2616 g T)

theorem ec96553_3747_1_2626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2616 g T)

@[reducible] noncomputable def ec96553_3747_1_2640 :
    Nat :=
  Nat.add ec96553_3747_1_2434 ec96553_3747_1_2494

theorem ec96553_3747_1_2647 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_623 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec96553_3747_1_136 ec96553_3747_1_778 (Nat.add ec96553_3747_1_342 ec96553_3747_1_442) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_623 (nat_lit 0) (ec96553_3747_1_156 ec96553_3747_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_3747_1_881) (ec96553_3747_1_876 ec96553_3747_1_24 ec96553_3747_1_623 ec96553_3747_1_290 ec96553_3747_1_874) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_3747_1_881 ec96553_3747_1_342 ec96553_3747_1_442 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_3747_1_881 ec96553_3747_1_267 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_3747_1_881 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_3747_1_881) (ec96553_3747_1_864 (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_3747_1_1826) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_3747_1_881 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec96553_3747_1_164) ec96553_3747_1_623 ec96553_3747_1_272 ec96553_3747_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_3747_1_881 ec96553_3747_1_164 ec96553_3747_1_177 (nat_lit 10000000000) (ec96553_3747_1_876 (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_3747_1_1826)) (ec96553_3747_1_864 ec96553_3747_1_24 ec96553_3747_1_623 ec96553_3747_1_290 ec96553_3747_1_874) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_3747_1_623 ec96553_3747_1_164 Bool.false (nat_lit 10000000000) (nat_lit 0) ec96553_3747_1_548)))

theorem ec96553_3747_1_2650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_623 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_3747_1_2647 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec96553_3747_1_2651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec96553_3747_1_623 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec96553_3747_1_2647

theorem ec96553_3747_1_2653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_3747_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_3747_1_345 g).1 (ec96553_3747_1_2650 g)

theorem ec96553_3747_1_2657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_437 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec96553_3747_1_437 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g) (ec96553_3747_1_2653 g)

theorem ec96553_3747_1_2658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_437 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_2653 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g)

theorem ec96553_3747_1_2664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_543 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_3747_1_543 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec96553_3747_1_528 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec96553_3747_1_2650 g)

theorem ec96553_3747_1_2670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)

theorem ec96553_3747_1_2671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)

theorem ec96553_3747_1_2679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)

theorem ec96553_3747_1_2680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)

theorem ec96553_3747_1_2683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2672 g T a)

theorem ec96553_3747_1_2725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_86 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_212 g T).1 (ec96553_3747_1_2658 g) (ec96553_3747_1_2137 T hT)

theorem ec96553_3747_1_2726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_86 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_86 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_212 g T).2.2.2.2.2.2.2.2.2.2.1 (ec96553_3747_1_2725 g T hT)

theorem ec96553_3747_1_2727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_622 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_498 g) (ec96553_3747_1_622 g) ((ec96553_3747_1_480 g).2.1 ((ec96553_3747_1_366 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_447 g) (ec96553_3747_1_29 g) ((ec96553_3747_1_343 g).1 (ec96553_3747_1_2650 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec96553_3747_1_29 g) (ec96553_3747_1_447 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec96553_3747_1_622 g) (ec96553_3747_1_498 g) (ec96553_3747_1_1401 g))

theorem ec96553_3747_1_2769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_909 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_620 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_3747_1_909 g) (ec96553_3747_1_620 g) Bool.false (nat_lit 2) (nat_lit 1) (ec96553_3747_1_890 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec96553_3747_1_2727 g)

@[reducible] noncomputable def ec96553_3747_1_2770 :
    Nat :=
  Nat.add ec96553_3747_1_2484 ec96553_3747_1_2600

theorem ec96553_3747_1_2771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)

theorem ec96553_3747_1_2772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)

theorem ec96553_3747_1_2774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)

theorem ec96553_3747_1_2775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)

theorem ec96553_3747_1_2776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2773 g T a)

theorem ec96553_3747_1_2787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_83 g) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_83 g)

@[reducible] noncomputable def ec96553_3747_1_2796 :
    Nat :=
  Nat.add ec96553_3747_1_2551 ec96553_3747_1_2640

theorem ec96553_3747_1_2801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec96553_3747_1_543 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_3747_1_560 g).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec96553_3747_1_112 (ec96553_3747_1_661 g) (Nat.add ec96553_3747_1_377 ec96553_3747_1_444) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_543 g) (nat_lit 0) (ec96553_3747_1_145 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_732 g)) (ec96553_3747_1_736 g (nat_lit 1) (ec96553_3747_1_543 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec96553_3747_1_1623 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_732 g) ec96553_3747_1_377 ec96553_3747_1_444 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_732 g) ec96553_3747_1_314 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_732 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec96553_3747_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_732 g)) (ec96553_3747_1_738 g ec96553_3747_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_3747_1_599 g) (ec96553_3747_1_734 g)) (ec96553_3747_1_2650 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_732 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec96553_3747_1_543 g) ec96553_3747_1_316 ec96553_3747_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_732 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_3747_1_255 (nat_lit 4) (ec96553_3747_1_736 g ec96553_3747_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_3747_1_599 g) (ec96553_3747_1_734 g))) (ec96553_3747_1_738 g (nat_lit 1) (ec96553_3747_1_543 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec96553_3747_1_1623 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_3747_1_543 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 0) (ec96553_3747_1_528 g)))))

theorem ec96553_3747_1_2805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_699 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_570 g) (ec96553_3747_1_699 g) (ec96553_3747_1_2801 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec96553_3747_1_699 g) (ec96553_3747_1_570 g) (ec96553_3747_1_1592 g))

theorem ec96553_3747_1_2806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_3747_1_165 g).2.2.2.2.2.2.2.2.2.2.1 ((ec96553_3747_1_165 g).1 (ec96553_3747_1_2650 g) (ec96553_3747_1_2658 g))

theorem ec96553_3747_1_2808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_371 g T (ec96553_3747_1_1111 g) (ec96553_3747_1_699 g) (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec96553_3747_1_365 g T) (nat_lit 2) (ec96553_3747_1_1084 g) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec96553_3747_1_450 g T (ec96553_3747_1_1084 g)) (ec96553_3747_1_1331 g T) (ec96553_3747_1_1469 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec96553_3747_1_365 g T) (ec96553_3747_1_1084 g) (ec96553_3747_1_524 g T) (ec96553_3747_1_1277 g) (ec96553_3747_1_1469 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_86 T) (ec96553_3747_1_387 g) (ec96553_3747_1_410 T) (ec96553_3747_1_524 g T) (ec96553_3747_1_71 g) (ec96553_3747_1_110 T) (ec96553_3747_1_62 g ec96553_3747_1_164 (ec96553_3747_1_410 T) (ec96553_3747_1_410 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec96553_3747_1_410 T)))) (ec96553_3747_1_1091 g) (ec96553_3747_1_62 g (ec96553_3747_1_410 T) (ec96553_3747_1_1277 g) (ec96553_3747_1_1388 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec96553_3747_1_86 T) ec96553_3747_1_164 (ec96553_3747_1_1277 g) (ec96553_3747_1_1277 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec96553_3747_1_1277 g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec96553_3747_1_1188 g) (ec96553_3747_1_86 T) (ec96553_3747_1_1370 g) (ec96553_3747_1_410 T) (ec96553_3747_1_1469 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec96553_3747_1_1084 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_1277 g) (ec96553_3747_1_387 g) (ec96553_3747_1_1370 g) (ec96553_3747_1_1091 g) (ec96553_3747_1_71 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_1277 g) ec96553_3747_1_164 (ec96553_3747_1_1277 g) (ec96553_3747_1_1278 g))) (ec96553_3747_1_110 T) (ec96553_3747_1_62 g (ec96553_3747_1_1277 g) (ec96553_3747_1_410 T) (ec96553_3747_1_1388 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec96553_3747_1_86 T) (ec96553_3747_1_1277 g) ec96553_3747_1_164 (ec96553_3747_1_1277 g) (ec96553_3747_1_1278 g)))))) (ec96553_3747_1_953 g T) (ec96553_3747_1_2027 g)

theorem ec96553_3747_1_2809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1084 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_691 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_3747_1_1084 g) (ec96553_3747_1_691 g) Bool.false (nat_lit 1) (nat_lit 2) (ec96553_3747_1_1369 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec96553_3747_1_2805 g)

theorem ec96553_3747_1_2811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_764 (ec96553_3747_1_2589 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_764 (ec96553_3747_1_979 g T) (ec96553_3747_1_2589 g T) (ec96553_3747_1_2613 g T)

theorem ec96553_3747_1_2815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_807 (ec96553_3747_1_2645 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_807 (ec96553_3747_1_979 g T) (ec96553_3747_1_2645 g T a) (ec96553_3747_1_2670 g T a)

theorem ec96553_3747_1_2818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_699 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_882 g T).1 (ec96553_3747_1_2725 g T hT) (ec96553_3747_1_2805 g)

theorem ec96553_3747_1_2819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_699 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_365 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_699 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_882 g T).2.2.2.2.2.2.2.2.2.2.1 (ec96553_3747_1_2818 g T hT)

theorem ec96553_3747_1_2820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_909 g) (ec96553_3747_1_86 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_909 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_86 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_994 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec96553_3747_1_994 g T).1 (ec96553_3747_1_200 (ec96553_3747_1_1486 g) (Nat.add ec96553_3747_1_378 ec96553_3747_1_430) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_909 g) (nat_lit 0) ec96553_3747_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_1550 g)) (ec96553_3747_1_1547 g (nat_lit 1) (ec96553_3747_1_909 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2255 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_1550 g) ec96553_3747_1_378 ec96553_3747_1_430 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_1550 g) ec96553_3747_1_287 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_1550 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_622 g) (nat_lit 0) ec96553_3747_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_1550 g)) (ec96553_3747_1_1551 g ec96553_3747_1_16 (ec96553_3747_1_622 g) (ec96553_3747_1_980 g) (ec96553_3747_1_1549 g)) (ec96553_3747_1_2727 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_1550 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_622 g)) (ec96553_3747_1_909 g) ec96553_3747_1_324 ec96553_3747_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_1550 g) (ec96553_3747_1_622 g) ec96553_3747_1_239 (nat_lit 2) (ec96553_3747_1_1547 g ec96553_3747_1_16 (ec96553_3747_1_622 g) (ec96553_3747_1_980 g) (ec96553_3747_1_1549 g))) (ec96553_3747_1_1551 g (nat_lit 1) (ec96553_3747_1_909 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2255 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_3747_1_909 g) (ec96553_3747_1_620 g) Bool.false (nat_lit 2) (nat_lit 0) (ec96553_3747_1_890 g))))) (ec96553_3747_1_2137 T hT))

theorem ec96553_3747_1_2822 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_83 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_638 (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_98 ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48) ec96553_3747_1_207 ec96553_3747_1_555 (Nat.add ec96553_3747_1_380 ec96553_3747_1_783) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_98 (nat_lit 0) (ec96553_3747_1_218 ec96553_3747_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_3747_1_645) (ec96553_3747_1_641 ec96553_3747_1_75 ec96553_3747_1_98 ec96553_3747_1_234 ec96553_3747_1_1451) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_660 ec96553_3747_1_380 ec96553_3747_1_783 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_3747_1_645 ec96553_3747_1_293 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_3747_1_645 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_89 (nat_lit 0) ec96553_3747_1_264 ec96553_3747_1_651 (ec96553_3747_1_640 (nat_lit 1) ec96553_3747_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec96553_3747_1_1755) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_1326 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_3747_1_89 ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec96553_3747_1_660 ec96553_3747_1_391 ec96553_3747_1_632 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_3747_1_645 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_93 (nat_lit 0) ec96553_3747_1_347 ec96553_3747_1_651 (ec96553_3747_1_640 ec96553_3747_1_119 ec96553_3747_1_93 ec96553_3747_1_424 ec96553_3747_1_644) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec96553_3747_1_120 ec96553_3747_1_423 (Nat.add ec96553_3747_1_373 ec96553_3747_1_433) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_93 (nat_lit 0) (ec96553_3747_1_139 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_3747_1_504) (ec96553_3747_1_503 (nat_lit 1) ec96553_3747_1_93 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec96553_3747_1_972) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_3747_1_504 ec96553_3747_1_373 ec96553_3747_1_433 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_3747_1_504 ec96553_3747_1_301 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_3747_1_504 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_84 (nat_lit 0) ec96553_3747_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_3747_1_504) (ec96553_3747_1_502 ec96553_3747_1_78 ec96553_3747_1_84 ec96553_3747_1_280 ec96553_3747_1_522) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec96553_3747_1_102 ec96553_3747_1_611 (Nat.add ec96553_3747_1_327 ec96553_3747_1_471) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_84 (nat_lit 0) (ec96553_3747_1_166 ec96553_3747_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_3747_1_682) (ec96553_3747_1_675 ec96553_3747_1_46 ec96553_3747_1_84 ec96553_3747_1_526 ec96553_3747_1_674) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_3747_1_682 ec96553_3747_1_327 ec96553_3747_1_471 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_3747_1_682 ec96553_3747_1_269 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_3747_1_682 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_468 (nat_lit 0) ec96553_3747_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_3747_1_682) (ec96553_3747_1_676 (nat_lit 1) ec96553_3747_1_468 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec96553_3747_1_1570) ec96553_3747_1_1326)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_3747_1_682 ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_274 ec96553_3747_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_3747_1_682 ec96553_3747_1_468 ec96553_3747_1_199 (nat_lit 594) (ec96553_3747_1_675 (nat_lit 1) ec96553_3747_1_468 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec96553_3747_1_1570)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_3747_1_682 ec96553_3747_1_84 ec96553_3747_1_281 (nat_lit 256) (ec96553_3747_1_676 ec96553_3747_1_46 ec96553_3747_1_84 ec96553_3747_1_526 ec96553_3747_1_674)) ec96553_3747_1_344))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_3747_1_504 ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_305 ec96553_3747_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_3747_1_504 ec96553_3747_1_84 ec96553_3747_1_241 (nat_lit 10) (ec96553_3747_1_503 ec96553_3747_1_78 ec96553_3747_1_84 ec96553_3747_1_280 ec96553_3747_1_522)) (ec96553_3747_1_502 (nat_lit 1) ec96553_3747_1_93 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec96553_3747_1_972) ec96553_3747_1_221))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_3747_1_645 ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_505 ec96553_3747_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec96553_3747_1_645 ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_300 ec96553_3747_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_3747_1_645 ec96553_3747_1_89 ec96553_3747_1_235 (nat_lit 10) (ec96553_3747_1_641 (nat_lit 1) ec96553_3747_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec96553_3747_1_1755)) (ec96553_3747_1_641 ec96553_3747_1_119 ec96553_3747_1_93 ec96553_3747_1_424 ec96553_3747_1_644)) (ec96553_3747_1_640 ec96553_3747_1_75 ec96553_3747_1_98 ec96553_3747_1_234 ec96553_3747_1_1451) ec96553_3747_1_338)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_3747_1_638 ec96553_3747_1_98 ec96553_3747_1_1050)) (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_2827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_932 (ec96553_3747_1_2749 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_932 ec96553_3747_1_85 (ec96553_3747_1_2749 g T a) (ec96553_3747_1_2774 g T a)

theorem ec96553_3747_1_2828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_745 (ec96553_3747_1_2564 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_745 ec96553_3747_1_85 (ec96553_3747_1_2564 g T) (ec96553_3747_1_2811 g T)

theorem ec96553_3747_1_2834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_793 (ec96553_3747_1_2634 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_793 (ec96553_3747_1_762 g T) (ec96553_3747_1_2634 g T a) (ec96553_3747_1_2815 g T a)

theorem ec96553_3747_1_2836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_1063 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1063 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_3747_1_1136 g).2.2.2.2.2.2.2.2.2.2.1 ((ec96553_3747_1_1136 g).1 (ec96553_3747_1_200 (ec96553_3747_1_1601 g) ec96553_3747_1_569 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1084 g) (nat_lit 0) ec96553_3747_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_1625 g)) (ec96553_3747_1_1630 g (nat_lit 1) (ec96553_3747_1_1084 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2280 g)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_1625 g) ec96553_3747_1_287 ec96553_3747_1_446 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_1625 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_699 g) (nat_lit 0) ec96553_3747_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_1625 g)) (ec96553_3747_1_1632 g ec96553_3747_1_16 (ec96553_3747_1_699 g) (ec96553_3747_1_1159 g) (ec96553_3747_1_1626 g)) (ec96553_3747_1_2805 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_1625 g) (ec96553_3747_1_699 g) (ec96553_3747_1_1111 g) ec96553_3747_1_239 ec96553_3747_1_277 (ec96553_3747_1_1630 g ec96553_3747_1_16 (ec96553_3747_1_699 g) (ec96553_3747_1_1159 g) (ec96553_3747_1_1626 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_1625 g) (ec96553_3747_1_1084 g) ec96553_3747_1_196 (nat_lit 2) (ec96553_3747_1_1632 g (nat_lit 1) (ec96553_3747_1_1084 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2280 g))) (ec96553_3747_1_2027 g)))) (ec96553_3747_1_2658 g))

theorem ec96553_3747_1_2838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_724 (ec96553_3747_1_2549 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_724 (ec96553_3747_1_559 g) (ec96553_3747_1_2549 g T) (ec96553_3747_1_2828 g T)

theorem ec96553_3747_1_2847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_915) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_915 (ec96553_3747_1_559 g) (ec96553_3747_1_2724 g T a) (ec96553_3747_1_2827 g T a)

theorem ec96553_3747_1_2848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_915 (ec96553_3747_1_2724 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_915 (ec96553_3747_1_559 g) (ec96553_3747_1_2724 g T a) (ec96553_3747_1_2827 g T a)

theorem ec96553_3747_1_2849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_915) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_915 (ec96553_3747_1_559 g) (ec96553_3747_1_2724 g T a) (ec96553_3747_1_2827 g T a)

theorem ec96553_3747_1_2858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_246 g) ec96553_3747_1_1898 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1442 ec96553_3747_1_1898) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1442 ec96553_3747_1_1898 (ec96553_3747_1_2617 g T ec96553_3747_1_724 (ec96553_3747_1_559 g) (ec96553_3747_1_2549 g T) (ec96553_3747_1_2828 g T))

theorem ec96553_3747_1_2862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_773 (ec96553_3747_1_2607 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_773 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2607 g T a) (ec96553_3747_1_2834 g T a)

theorem ec96553_3747_1_2864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_541 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_773) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_773 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2607 g T a) (ec96553_3747_1_2834 g T a)

theorem ec96553_3747_1_2867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_541 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_773) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_773 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2607 g T a) (ec96553_3747_1_2834 g T a)

theorem ec96553_3747_1_2878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_711 (ec96553_3747_1_2528 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_711 (ec96553_3747_1_106 g) (ec96553_3747_1_2528 g T) (ec96553_3747_1_2838 g T)

theorem ec96553_3747_1_2879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_1851 g T) (Nat.add ec96553_3747_1_258 ec96553_3747_1_434) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_1851 g T) ec96553_3747_1_258 ec96553_3747_1_434 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_1851 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_947 g T) (nat_lit 0) ec96553_3747_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_1851 g T)) (ec96553_3747_1_1849 g T (nat_lit 1) (ec96553_3747_1_947 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2365 g T)) (ec96553_3747_1_2818 g T hT)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_1851 g T) (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_190 ec96553_3747_1_315 (ec96553_3747_1_1846 g T (nat_lit 1) (ec96553_3747_1_947 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2365 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_1851 g T) (ec96553_3747_1_1331 g T) ec96553_3747_1_268 (nat_lit 2) (ec96553_3747_1_1849 g T ec96553_3747_1_16 (ec96553_3747_1_1331 g T) (ec96553_3747_1_1024 g T) (ec96553_3747_1_1847 g T))) (ec96553_3747_1_2808 g T))

theorem ec96553_3747_1_2889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1331 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_200 (ec96553_3747_1_1809 g T) (Nat.add ec96553_3747_1_258 ec96553_3747_1_434) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1331 g T) (nat_lit 0) ec96553_3747_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_1851 g T)) (ec96553_3747_1_1846 g T ec96553_3747_1_16 (ec96553_3747_1_1331 g T) (ec96553_3747_1_1024 g T) (ec96553_3747_1_1847 g T)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_2879 g T hT)

theorem ec96553_3747_1_2890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_1188 g) (ec96553_3747_1_86 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1188 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_86 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec96553_3747_1_1188 g) (ec96553_3747_1_86 T)).2.2.2.2.2.2.2.2.2.2.1 (ec96553_3747_1_2889 g T hT)

theorem ec96553_3747_1_2891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_719 g) (Nat.add ec96553_3747_1_388 ec96553_3747_1_607) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_743 g ec96553_3747_1_388 ec96553_3747_1_607 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_719 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_91 g) (nat_lit 0) ec96553_3747_1_348 (ec96553_3747_1_742 g) (ec96553_3747_1_722 g ec96553_3747_1_105 (ec96553_3747_1_91 g) (ec96553_3747_1_530 g) (ec96553_3747_1_730 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec96553_3747_1_137 (ec96553_3747_1_609 g) (Nat.add ec96553_3747_1_334 ec96553_3747_1_438) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_462 g) (nat_lit 0) (ec96553_3747_1_161 ec96553_3747_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_678 g)) (ec96553_3747_1_679 g ec96553_3747_1_7 (ec96553_3747_1_462 g) (ec96553_3747_1_279 g) (ec96553_3747_1_681 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_678 g) ec96553_3747_1_334 ec96553_3747_1_438 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_678 g) ec96553_3747_1_243 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_678 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_83 g) (nat_lit 0) ec96553_3747_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_678 g)) (ec96553_3747_1_677 g (nat_lit 1) (ec96553_3747_1_83 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec96553_3747_1_1576 g)) (ec96553_3747_1_2822 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_678 g) (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_251 ec96553_3747_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_678 g) (ec96553_3747_1_83 g) ec96553_3747_1_205 (nat_lit 100) (ec96553_3747_1_679 g (nat_lit 1) (ec96553_3747_1_83 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec96553_3747_1_1576 g))) (ec96553_3747_1_677 g ec96553_3747_1_7 (ec96553_3747_1_462 g) (ec96553_3747_1_279 g) (ec96553_3747_1_681 g)) (ec96553_3747_1_368 g)))) (ec96553_3747_1_2657 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_719 g) (ec96553_3747_1_257 g) (ec96553_3747_1_358 g) ec96553_3747_1_511 ec96553_3747_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_719 g) (ec96553_3747_1_83 g) (ec96553_3747_1_91 g) ec96553_3747_1_325 ec96553_3747_1_346 (ec96553_3747_1_737 g ec96553_3747_1_16 (ec96553_3747_1_83 g) (ec96553_3747_1_421 g) (ec96553_3747_1_1615 g)) (ec96553_3747_1_737 g ec96553_3747_1_105 (ec96553_3747_1_91 g) (ec96553_3747_1_530 g) (ec96553_3747_1_730 g))) (ec96553_3747_1_722 g (nat_lit 1) (ec96553_3747_1_358 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_1966 g)) (ec96553_3747_1_2806 g))

theorem ec96553_3747_1_2923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_222 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_698 (ec96553_3747_1_222 g T) (ec96553_3747_1_2519 g T) (ec96553_3747_1_2878 g T)

theorem ec96553_3747_1_2924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_698 (ec96553_3747_1_2519 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_698 (ec96553_3747_1_222 g T) (ec96553_3747_1_2519 g T) (ec96553_3747_1_2878 g T)

theorem ec96553_3747_1_2925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_222 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_698 (ec96553_3747_1_222 g T) (ec96553_3747_1_2519 g T) (ec96553_3747_1_2878 g T)

theorem ec96553_3747_1_2926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_875 (ec96553_3747_1_2721 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_875 (ec96553_3747_1_106 g) (ec96553_3747_1_2721 g T a) (ec96553_3747_1_2848 g T a)

theorem ec96553_3747_1_2927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_106 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_875) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_875 (ec96553_3747_1_106 g) (ec96553_3747_1_2721 g T a) (ec96553_3747_1_2848 g T a)

theorem ec96553_3747_1_2928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_106 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_875) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_875 (ec96553_3747_1_106 g) (ec96553_3747_1_2721 g T a) (ec96553_3747_1_2848 g T a)

theorem ec96553_3747_1_2930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_751 (ec96553_3747_1_2596 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_751 (ec96553_3747_1_947 g T) (ec96553_3747_1_2596 g T a) (ec96553_3747_1_2862 g T a)

theorem ec96553_3747_1_2932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_751) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_751 (ec96553_3747_1_947 g T) (ec96553_3747_1_2596 g T a) (ec96553_3747_1_2862 g T a)

theorem ec96553_3747_1_2933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_751) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_751 (ec96553_3747_1_947 g T) (ec96553_3747_1_2596 g T a) (ec96553_3747_1_2862 g T a)

theorem ec96553_3747_1_2961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_489 ec96553_3747_1_898 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_222 g T) ec96553_3747_1_489) (Nat.add ec96553_3747_1_1398 ec96553_3747_1_898) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2618 g T (ec96553_3747_1_222 g T) ec96553_3747_1_489 ec96553_3747_1_1398 ec96553_3747_1_898 (ec96553_3747_1_2925 g T)

theorem ec96553_3747_1_2963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_1114 g T) ec96553_3747_1_1071 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1394 ec96553_3747_1_1071) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2624 g T (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) ec96553_3747_1_1394 ec96553_3747_1_1071 (ec96553_3747_1_2923 g T)

theorem ec96553_3747_1_2970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_669 (ec96553_3747_1_2508 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_669 (ec96553_3747_1_593 g) (ec96553_3747_1_2508 g T) (ec96553_3747_1_2924 g T)

theorem ec96553_3747_1_2990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_731) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_731 ec96553_3747_1_85 (ec96553_3747_1_2584 g T a) (ec96553_3747_1_2930 g T a)

theorem ec96553_3747_1_2992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_731) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_731 ec96553_3747_1_85 (ec96553_3747_1_2584 g T a) (ec96553_3747_1_2930 g T a)

theorem ec96553_3747_1_2996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_731 (ec96553_3747_1_2584 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_731 ec96553_3747_1_85 (ec96553_3747_1_2584 g T a) (ec96553_3747_1_2930 g T a)

theorem ec96553_3747_1_3003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_222 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_846) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_846 (ec96553_3747_1_222 g T) (ec96553_3747_1_2717 g T a) (ec96553_3747_1_2926 g T a)

theorem ec96553_3747_1_3004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_222 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_846) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_846 (ec96553_3747_1_222 g T) (ec96553_3747_1_2717 g T a) (ec96553_3747_1_2926 g T a)

theorem ec96553_3747_1_3005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_846 (ec96553_3747_1_2717 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_846 (ec96553_3747_1_222 g T) (ec96553_3747_1_2717 g T a) (ec96553_3747_1_2926 g T a)

theorem ec96553_3747_1_3013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_650 (ec96553_3747_1_2488 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_650 (ec96553_3747_1_479 g) (ec96553_3747_1_2488 g T) (ec96553_3747_1_2970 g T)

theorem ec96553_3747_1_3018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_719 g) (Nat.add ec96553_3747_1_359 ec96553_3747_1_776) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_743 g ec96553_3747_1_359 ec96553_3747_1_776 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_719 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_83 g) (nat_lit 0) ec96553_3747_1_292 (ec96553_3747_1_742 g) (ec96553_3747_1_722 g ec96553_3747_1_16 (ec96553_3747_1_83 g) (ec96553_3747_1_421 g) (ec96553_3747_1_1615 g)) (ec96553_3747_1_2822 g)) (ec96553_3747_1_2891 g)

theorem ec96553_3747_1_3021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_358 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_237 (ec96553_3747_1_639 g) (ec96553_3747_1_379 ec96553_3747_1_776) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_358 g) (nat_lit 0) ec96553_3747_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_719 g)) (ec96553_3747_1_737 g (nat_lit 1) (ec96553_3747_1_358 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_1966 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_3018 g)

theorem ec96553_3747_1_3022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_358 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_358 g) (ec96553_3747_1_3021 g)

theorem ec96553_3747_1_3023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_307 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec96553_3747_1_384 g a) (ec96553_3747_1_307 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.q_deg g a) (ec96553_3747_1_369 g a) (ec96553_3747_1_3022 g)

theorem ec96553_3747_1_3041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_704) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_704 (ec96553_3747_1_559 g) (ec96553_3747_1_2555 g T a) (ec96553_3747_1_2996 g T a)

theorem ec96553_3747_1_3042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_704) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_704 (ec96553_3747_1_559 g) (ec96553_3747_1_2555 g T a) (ec96553_3747_1_2996 g T a)

theorem ec96553_3747_1_3043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_704 (ec96553_3747_1_2555 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_704 (ec96553_3747_1_559 g) (ec96553_3747_1_2555 g T a) (ec96553_3747_1_2996 g T a)

theorem ec96553_3747_1_3056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_634) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_634 (ec96553_3747_1_713 g) (ec96553_3747_1_2462 g T) (ec96553_3747_1_3013 g T)

theorem ec96553_3747_1_3057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_634 (ec96553_3747_1_2462 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_634 (ec96553_3747_1_713 g) (ec96553_3747_1_2462 g T) (ec96553_3747_1_3013 g T)

theorem ec96553_3747_1_3071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_812) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_812 (ec96553_3747_1_593 g) (ec96553_3747_1_2665 g T a) (ec96553_3747_1_3005 g T a)

theorem ec96553_3747_1_3072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_812) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_812 (ec96553_3747_1_593 g) (ec96553_3747_1_2665 g T a) (ec96553_3747_1_3005 g T a)

theorem ec96553_3747_1_3073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_812 (ec96553_3747_1_2665 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_812 (ec96553_3747_1_593 g) (ec96553_3747_1_2665 g T a) (ec96553_3747_1_3005 g T a)

theorem ec96553_3747_1_3092 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_615 (ec96553_3747_1_2448 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_615 (ec96553_3747_1_510 g) (ec96553_3747_1_2448 g T) (ec96553_3747_1_3057 g T)

theorem ec96553_3747_1_3093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_694 (ec96553_3747_1_593 g) (ec96553_3747_1_2530 g T a) (ec96553_3747_1_3043 g T a)

theorem ec96553_3747_1_3094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_694 (ec96553_3747_1_593 g) (ec96553_3747_1_2530 g T a) (ec96553_3747_1_3043 g T a)

theorem ec96553_3747_1_3096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_694 (ec96553_3747_1_2530 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_694 (ec96553_3747_1_593 g) (ec96553_3747_1_2530 g T a) (ec96553_3747_1_3043 g T a)

theorem ec96553_3747_1_3133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_601) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_601 ec96553_3747_1_89 (ec96553_3747_1_2441 g T) (ec96553_3747_1_3092 g T)

theorem ec96553_3747_1_3134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_601 (ec96553_3747_1_2441 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_601 ec96553_3747_1_89 (ec96553_3747_1_2441 g T) (ec96553_3747_1_3092 g T)

theorem ec96553_3747_1_3135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_601) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_601 ec96553_3747_1_89 (ec96553_3747_1_2441 g T) (ec96553_3747_1_3092 g T)

theorem ec96553_3747_1_3159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_479 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_794) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_794 (ec96553_3747_1_479 g) (ec96553_3747_1_2649 g T a) (ec96553_3747_1_3073 g T a)

theorem ec96553_3747_1_3160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_794 (ec96553_3747_1_2649 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_794 (ec96553_3747_1_479 g) (ec96553_3747_1_2649 g T a) (ec96553_3747_1_3073 g T a)

theorem ec96553_3747_1_3161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_479 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_794) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_794 (ec96553_3747_1_479 g) (ec96553_3747_1_2649 g T a) (ec96553_3747_1_3073 g T a)

theorem ec96553_3747_1_3166 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_667 (ec96553_3747_1_2515 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_667 (ec96553_3747_1_713 g) (ec96553_3747_1_2515 g T a) (ec96553_3747_1_3096 g T a)

theorem ec96553_3747_1_3167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_667) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_667 (ec96553_3747_1_713 g) (ec96553_3747_1_2515 g T a) (ec96553_3747_1_3096 g T a)

theorem ec96553_3747_1_3169 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_667) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_667 (ec96553_3747_1_713 g) (ec96553_3747_1_2515 g T a) (ec96553_3747_1_3096 g T a)

theorem ec96553_3747_1_3175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1283) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2619 g T ec96553_3747_1_89 ec96553_3747_1_1283 (nat_lit 10) (ec96553_3747_1_3133 g T)

theorem ec96553_3747_1_3192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_642 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_565) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_565 (ec96553_3747_1_642 g) (ec96553_3747_1_2411 g T) (ec96553_3747_1_3134 g T)

theorem ec96553_3747_1_3193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_565 (ec96553_3747_1_2411 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_565 (ec96553_3747_1_642 g) (ec96553_3747_1_2411 g T) (ec96553_3747_1_3134 g T)

theorem ec96553_3747_1_3211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_649) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_649 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2493 g T a) (ec96553_3747_1_3166 g T a)

theorem ec96553_3747_1_3214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_649 (ec96553_3747_1_2493 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_649 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2493 g T a) (ec96553_3747_1_3166 g T a)

theorem ec96553_3747_1_3215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_649) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_649 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2493 g T a) (ec96553_3747_1_3166 g T a)

theorem ec96553_3747_1_3218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_89 ec96553_3747_1_1297 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_642 g) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1274 ec96553_3747_1_1297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2618 g T (ec96553_3747_1_642 g) ec96553_3747_1_89 ec96553_3747_1_1274 ec96553_3747_1_1297 (ec96553_3747_1_3192 g T)

theorem ec96553_3747_1_3230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_547) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_547 (ec96553_3747_1_462 g) (ec96553_3747_1_2382 g T) (ec96553_3747_1_3193 g T)

theorem ec96553_3747_1_3232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_547 (ec96553_3747_1_2382 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_547 (ec96553_3747_1_462 g) (ec96553_3747_1_2382 g T) (ec96553_3747_1_3193 g T)

theorem ec96553_3747_1_3235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_404 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_769 (ec96553_3747_1_404 g a) (ec96553_3747_1_2643 g T a) (ec96553_3747_1_3160 g T a)

theorem ec96553_3747_1_3236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_404 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_769 (ec96553_3747_1_404 g a) (ec96553_3747_1_2643 g T a) (ec96553_3747_1_3160 g T a)

theorem ec96553_3747_1_3237 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_769 (ec96553_3747_1_2643 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_769 (ec96553_3747_1_404 g a) (ec96553_3747_1_2643 g T a) (ec96553_3747_1_3160 g T a)

theorem ec96553_3747_1_3259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_91 g) ec96553_3747_1_1169 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1237 ec96553_3747_1_1169) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2624 g T (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1237 ec96553_3747_1_1169 (ec96553_3747_1_3230 g T)

theorem ec96553_3747_1_3264 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_536 (ec96553_3747_1_2358 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_536 (ec96553_3747_1_464 g) (ec96553_3747_1_2358 g T) (ec96553_3747_1_3232 g T)

theorem ec96553_3747_1_3270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_626 (ec96553_3747_1_2475 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_626 ec96553_3747_1_89 (ec96553_3747_1_2475 g T a) (ec96553_3747_1_3214 g T a)

theorem ec96553_3747_1_3272 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_626) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_626 ec96553_3747_1_89 (ec96553_3747_1_2475 g T a) (ec96553_3747_1_3214 g T a)

theorem ec96553_3747_1_3273 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_626) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_626 ec96553_3747_1_89 (ec96553_3747_1_2475 g T a) (ec96553_3747_1_3214 g T a)

theorem ec96553_3747_1_3307 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_520) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_520 (ec96553_3747_1_91 g) (ec96553_3747_1_2342 g T) (ec96553_3747_1_3264 g T)

theorem ec96553_3747_1_3308 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_520) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_520 (ec96553_3747_1_91 g) (ec96553_3747_1_2342 g T) (ec96553_3747_1_3264 g T)

theorem ec96553_3747_1_3309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_520 (ec96553_3747_1_2342 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_520 (ec96553_3747_1_91 g) (ec96553_3747_1_2342 g T) (ec96553_3747_1_3264 g T)

theorem ec96553_3747_1_3322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_754 (ec96553_3747_1_2636 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_754 (ec96553_3747_1_606 g T) (ec96553_3747_1_2636 g T a) (ec96553_3747_1_3237 g T a)

theorem ec96553_3747_1_3323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_606 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_754 (ec96553_3747_1_606 g T) (ec96553_3747_1_2636 g T a) (ec96553_3747_1_3237 g T a)

theorem ec96553_3747_1_3324 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_606 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_754 (ec96553_3747_1_606 g T) (ec96553_3747_1_2636 g T a) (ec96553_3747_1_3237 g T a)

theorem ec96553_3747_1_3340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_619 (ec96553_3747_1_2450 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_619 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2450 g T a) (ec96553_3747_1_3270 g T a)

theorem ec96553_3747_1_3341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_619) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_619 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2450 g T a) (ec96553_3747_1_3270 g T a)

theorem ec96553_3747_1_3346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_997 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_619) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_619 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2450 g T a) (ec96553_3747_1_3270 g T a)

theorem ec96553_3747_1_3352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1177 ec96553_3747_1_1129) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2621 g T (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1177 ec96553_3747_1_1129 (ec96553_3747_1_3307 g T)

theorem ec96553_3747_1_3358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_499 (ec96553_3747_1_2322 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_499 (ec96553_3747_1_83 g) (ec96553_3747_1_2322 g T) (ec96553_3747_1_3309 g T)

theorem ec96553_3747_1_3359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_499 (ec96553_3747_1_83 g) (ec96553_3747_1_2322 g T) (ec96553_3747_1_3309 g T)

theorem ec96553_3747_1_3396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_595) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_595 (ec96553_3747_1_462 g) (ec96553_3747_1_2440 g T a) (ec96553_3747_1_3340 g T a)

theorem ec96553_3747_1_3397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_595) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_595 (ec96553_3747_1_462 g) (ec96553_3747_1_2440 g T a) (ec96553_3747_1_3340 g T a)

theorem ec96553_3747_1_3400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_595 (ec96553_3747_1_2440 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_595 (ec96553_3747_1_462 g) (ec96553_3747_1_2440 g T a) (ec96553_3747_1_3340 g T a)

theorem ec96553_3747_1_3409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_85 ec96553_3747_1_1449 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1163 ec96553_3747_1_1449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2618 g T (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1163 ec96553_3747_1_1449 (ec96553_3747_1_3359 g T)

theorem ec96553_3747_1_3412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_459 (ec96553_3747_1_154 T) (ec96553_3747_1_2298 g T) (ec96553_3747_1_3358 g T)

theorem ec96553_3747_1_3413 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_459 (ec96553_3747_1_2298 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_459 (ec96553_3747_1_154 T) (ec96553_3747_1_2298 g T) (ec96553_3747_1_3358 g T)

theorem ec96553_3747_1_3414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_459 (ec96553_3747_1_154 T) (ec96553_3747_1_2298 g T) (ec96553_3747_1_3358 g T)

theorem ec96553_3747_1_3416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_739 (ec96553_3747_1_2606 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_739 (ec96553_3747_1_830 g T a) (ec96553_3747_1_2606 g T a) (ec96553_3747_1_3322 g T a)

theorem ec96553_3747_1_3417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_830 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_739 (ec96553_3747_1_830 g T a) (ec96553_3747_1_2606 g T a) (ec96553_3747_1_3322 g T a)

theorem ec96553_3747_1_3418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_830 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_739 (ec96553_3747_1_830 g T a) (ec96553_3747_1_2606 g T a) (ec96553_3747_1_3322 g T a)

theorem ec96553_3747_1_3442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_449 (ec96553_3747_1_924 g) (ec96553_3747_1_2239 g T) (ec96553_3747_1_3413 g T)

theorem ec96553_3747_1_3443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_449 (ec96553_3747_1_2239 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_449 (ec96553_3747_1_924 g) (ec96553_3747_1_2239 g T) (ec96553_3747_1_3413 g T)

theorem ec96553_3747_1_3444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_924 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_449 (ec96553_3747_1_924 g) (ec96553_3747_1_2239 g T) (ec96553_3747_1_3413 g T)

theorem ec96553_3747_1_3453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_566) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_566 (ec96553_3747_1_91 g) (ec96553_3747_1_2425 g T a) (ec96553_3747_1_3400 g T a)

theorem ec96553_3747_1_3456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_566 (ec96553_3747_1_2425 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_566 (ec96553_3747_1_91 g) (ec96553_3747_1_2425 g T a) (ec96553_3747_1_3400 g T a)

theorem ec96553_3747_1_3457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_566) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_566 (ec96553_3747_1_91 g) (ec96553_3747_1_2425 g T a) (ec96553_3747_1_3400 g T a)

theorem ec96553_3747_1_3473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_154 T) ec96553_3747_1_1132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_924 g) (ec96553_3747_1_154 T)) (Nat.add ec96553_3747_1_1092 ec96553_3747_1_1132) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2618 g T (ec96553_3747_1_924 g) (ec96553_3747_1_154 T) ec96553_3747_1_1092 ec96553_3747_1_1132 (ec96553_3747_1_3442 g T)

theorem ec96553_3747_1_3475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_1114 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_408) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_408 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2075 g T) (ec96553_3747_1_3443 g T)

theorem ec96553_3747_1_3476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1114 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_408) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_408 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2075 g T) (ec96553_3747_1_3443 g T)

theorem ec96553_3747_1_3477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_408 (ec96553_3747_1_2075 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_408 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2075 g T) (ec96553_3747_1_3443 g T)

theorem ec96553_3747_1_3479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_686 g) ec96553_3747_1_1854 → @Eq.{1} Real (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1093 ec96553_3747_1_1854) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) ec96553_3747_1_1093 ec96553_3747_1_1854 (ec96553_3747_1_3444 g T)

theorem ec96553_3747_1_3481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_705 (ec96553_3747_1_2601 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_705 ec96553_3747_1_87 (ec96553_3747_1_2601 g T a) (ec96553_3747_1_3416 g T a)

theorem ec96553_3747_1_3482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_705) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_705 ec96553_3747_1_87 (ec96553_3747_1_2601 g T a) (ec96553_3747_1_3416 g T a)

theorem ec96553_3747_1_3483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_705) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_705 ec96553_3747_1_87 (ec96553_3747_1_2601 g T a) (ec96553_3747_1_3416 g T a)

theorem ec96553_3747_1_3495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_551 (ec96553_3747_1_2408 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_551 (ec96553_3747_1_83 g) (ec96553_3747_1_2408 g T a) (ec96553_3747_1_3456 g T a)

theorem ec96553_3747_1_3496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_551 (ec96553_3747_1_83 g) (ec96553_3747_1_2408 g T a) (ec96553_3747_1_3456 g T a)

theorem ec96553_3747_1_3499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_551 (ec96553_3747_1_83 g) (ec96553_3747_1_2408 g T a) (ec96553_3747_1_3456 g T a)

theorem ec96553_3747_1_3512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_398 (ec96553_3747_1_1988 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_398 ec96553_3747_1_84 (ec96553_3747_1_1988 g T) (ec96553_3747_1_3477 g T)

theorem ec96553_3747_1_3514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_398) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_398 ec96553_3747_1_84 (ec96553_3747_1_1988 g T) (ec96553_3747_1_3477 g T)

theorem ec96553_3747_1_3515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_1052 g T) ec96553_3747_1_1696 → @Eq.{1} Real (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1066 ec96553_3747_1_1696) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) ec96553_3747_1_1066 ec96553_3747_1_1696 (ec96553_3747_1_3476 g T)

theorem ec96553_3747_1_3537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1163 ec96553_3747_1_1449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3409 g T (ec96553_3747_1_2614 g T ec96553_3747_1_745 ec96553_3747_1_85 (ec96553_3747_1_2564 g T) (ec96553_3747_1_2811 g T))

theorem ec96553_3747_1_3539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1030) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2619 g T ec96553_3747_1_84 ec96553_3747_1_1030 (nat_lit 10) (ec96553_3747_1_3514 g T)

theorem ec96553_3747_1_3541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_533) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_533 (ec96553_3747_1_154 T) (ec96553_3747_1_2389 g T a) (ec96553_3747_1_3495 g T a)

theorem ec96553_3747_1_3543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_533) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_533 (ec96553_3747_1_154 T) (ec96553_3747_1_2389 g T a) (ec96553_3747_1_3495 g T a)

theorem ec96553_3747_1_3545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_533 (ec96553_3747_1_2389 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_533 (ec96553_3747_1_154 T) (ec96553_3747_1_2389 g T a) (ec96553_3747_1_3495 g T a)

theorem ec96553_3747_1_3549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_356 (ec96553_3747_1_1928 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_356 ec96553_3747_1_93 (ec96553_3747_1_1928 g T) (ec96553_3747_1_3512 g T)

theorem ec96553_3747_1_3550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_356) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_356 ec96553_3747_1_93 (ec96553_3747_1_1928 g T) (ec96553_3747_1_3512 g T)

theorem ec96553_3747_1_3551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_356) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_356 ec96553_3747_1_93 (ec96553_3747_1_1928 g T) (ec96553_3747_1_3512 g T)

theorem ec96553_3747_1_3560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_683 (ec96553_3747_1_2586 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_683 (ec96553_3747_1_713 g) (ec96553_3747_1_2586 g T a) (ec96553_3747_1_3481 g T a)

theorem ec96553_3747_1_3561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_683 (ec96553_3747_1_713 g) (ec96553_3747_1_2586 g T a) (ec96553_3747_1_3481 g T a)

theorem ec96553_3747_1_3562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_683 (ec96553_3747_1_713 g) (ec96553_3747_1_2586 g T a) (ec96553_3747_1_3481 g T a)

theorem ec96553_3747_1_3579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_93 ec96553_3747_1_989 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1065 ec96553_3747_1_989) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1065 ec96553_3747_1_989 (ec96553_3747_1_3539 g T)

theorem ec96553_3747_1_3580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_298 ec96553_3747_1_98 (ec96553_3747_1_1838 g T) (ec96553_3747_1_3549 g T)

theorem ec96553_3747_1_3581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_298 ec96553_3747_1_98 (ec96553_3747_1_1838 g T) (ec96553_3747_1_3549 g T)

theorem ec96553_3747_1_3582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_298 (ec96553_3747_1_1838 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_298 ec96553_3747_1_98 (ec96553_3747_1_1838 g T) (ec96553_3747_1_3549 g T)

theorem ec96553_3747_1_3592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_519) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_519 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2336 g T a) (ec96553_3747_1_3545 g T a)

theorem ec96553_3747_1_3596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_519 (ec96553_3747_1_2336 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_519 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2336 g T a) (ec96553_3747_1_3545 g T a)

theorem ec96553_3747_1_3597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_519) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_519 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2336 g T a) (ec96553_3747_1_3545 g T a)

theorem ec96553_3747_1_3608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_271 ec96553_3747_1_638 (ec96553_3747_1_1587 g T) (ec96553_3747_1_3582 g T)

theorem ec96553_3747_1_3609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_271 ec96553_3747_1_638 (ec96553_3747_1_1587 g T) (ec96553_3747_1_3582 g T)

theorem ec96553_3747_1_3610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_271 (ec96553_3747_1_1587 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_271 ec96553_3747_1_638 (ec96553_3747_1_1587 g T) (ec96553_3747_1_3582 g T)

theorem ec96553_3747_1_3611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_638 ec96553_3747_1_942 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_959 ec96553_3747_1_942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_959 ec96553_3747_1_942 (ec96553_3747_1_3580 g T)

theorem ec96553_3747_1_3616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_510 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_665) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_665 (ec96553_3747_1_510 g) (ec96553_3747_1_2561 g T a) (ec96553_3747_1_3560 g T a)

theorem ec96553_3747_1_3617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_665 (ec96553_3747_1_2561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_665 (ec96553_3747_1_510 g) (ec96553_3747_1_2561 g T a) (ec96553_3747_1_3560 g T a)

theorem ec96553_3747_1_3618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_510 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_665) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_665 (ec96553_3747_1_510 g) (ec96553_3747_1_2561 g T a) (ec96553_3747_1_3560 g T a)

theorem ec96553_3747_1_3643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_487 (ec96553_3747_1_2258 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_487 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2258 g T a) (ec96553_3747_1_3596 g T a)

theorem ec96553_3747_1_3644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1331 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_487) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_487 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2258 g T a) (ec96553_3747_1_3596 g T a)

theorem ec96553_3747_1_3647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_487) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_487 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2258 g T a) (ec96553_3747_1_3596 g T a)

theorem ec96553_3747_1_3654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_180 (ec96553_3747_1_781 g T) (ec96553_3747_1_863 g T) (ec96553_3747_1_3610 g T)

theorem ec96553_3747_1_3655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_180 (ec96553_3747_1_781 g T) (ec96553_3747_1_863 g T) (ec96553_3747_1_3610 g T)

theorem ec96553_3747_1_3656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_180 (ec96553_3747_1_863 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_180 (ec96553_3747_1_781 g T) (ec96553_3747_1_863 g T) (ec96553_3747_1_3610 g T)

theorem ec96553_3747_1_3658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_83 g) ec96553_3747_1_1163 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_937 ec96553_3747_1_1163) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2624 g T ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_937 ec96553_3747_1_1163 (ec96553_3747_1_3609 g T)

theorem ec96553_3747_1_3669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_131 (ec96553_3747_1_572 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_131 ec96553_3747_1_468 (ec96553_3747_1_572 g T) (ec96553_3747_1_3656 g T)

theorem ec96553_3747_1_3670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_131) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_131 ec96553_3747_1_468 (ec96553_3747_1_572 g T) (ec96553_3747_1_3656 g T)

theorem ec96553_3747_1_3682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_254 g T ec96553_3747_1_489) ec96553_3747_1_1770 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_254 g T ec96553_3747_1_489) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_897 ec96553_3747_1_1770) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2624 g T (ec96553_3747_1_781 g T) (ec96553_3747_1_254 g T ec96553_3747_1_489) ec96553_3747_1_897 ec96553_3747_1_1770 (ec96553_3747_1_3655 g T)

theorem ec96553_3747_1_3687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_461) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_461 ec96553_3747_1_84 (ec96553_3747_1_2216 g T a) (ec96553_3747_1_3643 g T a)

theorem ec96553_3747_1_3688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_461) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_461 ec96553_3747_1_84 (ec96553_3747_1_2216 g T a) (ec96553_3747_1_3643 g T a)

theorem ec96553_3747_1_3690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_461 (ec96553_3747_1_2216 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_461 ec96553_3747_1_84 (ec96553_3747_1_2216 g T a) (ec96553_3747_1_3643 g T a)

theorem ec96553_3747_1_3706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_656 (ec96553_3747_1_2527 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_656 (ec96553_3747_1_1113 g) (ec96553_3747_1_2527 g T a) (ec96553_3747_1_3617 g T a)

theorem ec96553_3747_1_3707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1113 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_656) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_656 (ec96553_3747_1_1113 g) (ec96553_3747_1_2527 g T a) (ec96553_3747_1_3617 g T a)

theorem ec96553_3747_1_3708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1113 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_656) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_656 (ec96553_3747_1_1113 g) (ec96553_3747_1_2527 g T a) (ec96553_3747_1_3617 g T a)

theorem ec96553_3747_1_3716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_21 (ec96553_3747_1_395 g T) ec96553_3747_1_320 (ec96553_3747_1_3669 g T)

theorem ec96553_3747_1_3717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_21 (ec96553_3747_1_395 g T) ec96553_3747_1_320 (ec96553_3747_1_3669 g T)

theorem ec96553_3747_1_3720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468) (Nat.mul (nat_lit 3) ec96553_3747_1_883) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2622 g T ec96553_3747_1_468 ec96553_3747_1_883 (nat_lit 3) (ec96553_3747_1_3670 g T)

theorem ec96553_3747_1_3740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_426) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_426 ec96553_3747_1_93 (ec96553_3747_1_2181 g T a) (ec96553_3747_1_3690 g T a)

theorem ec96553_3747_1_3742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_426 (ec96553_3747_1_2181 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_426 ec96553_3747_1_93 (ec96553_3747_1_2181 g T a) (ec96553_3747_1_3690 g T a)

theorem ec96553_3747_1_3743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_426) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_426 ec96553_3747_1_93 (ec96553_3747_1_2181 g T a) (ec96553_3747_1_3690 g T a)

theorem ec96553_3747_1_3750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_1329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_833 ec96553_3747_1_1329) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2621 g T (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_833 ec96553_3747_1_1329 (ec96553_3747_1_3717 g T)

theorem ec96553_3747_1_3777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_636) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_636 ec96553_3747_1_89 (ec96553_3747_1_2518 g T a) (ec96553_3747_1_3706 g T a)

theorem ec96553_3747_1_3778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_636) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_636 ec96553_3747_1_89 (ec96553_3747_1_2518 g T a) (ec96553_3747_1_3706 g T a)

theorem ec96553_3747_1_3779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_636 (ec96553_3747_1_2518 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_636 ec96553_3747_1_89 (ec96553_3747_1_2518 g T a) (ec96553_3747_1_3706 g T a)

theorem ec96553_3747_1_3784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1478 ec96553_3747_1_895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1478 ec96553_3747_1_895 (ec96553_3747_1_2617 g T ec96553_3747_1_764 (ec96553_3747_1_979 g T) (ec96553_3747_1_2589 g T) (ec96553_3747_1_2613 g T)) (ec96553_3747_1_3654 g T)

theorem ec96553_3747_1_3789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_418 (ec96553_3747_1_2150 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_418 ec96553_3747_1_98 (ec96553_3747_1_2150 g T a) (ec96553_3747_1_3742 g T a)

theorem ec96553_3747_1_3792 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_418) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_418 ec96553_3747_1_98 (ec96553_3747_1_2150 g T a) (ec96553_3747_1_3742 g T a)

theorem ec96553_3747_1_3793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_418) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_418 ec96553_3747_1_98 (ec96553_3747_1_2150 g T a) (ec96553_3747_1_3742 g T a)

theorem ec96553_3747_1_3798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_642 g) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1274 ec96553_3747_1_1297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3218 g T (ec96553_3747_1_3135 g T)

theorem ec96553_3747_1_3799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1442 ec96553_3747_1_1898) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2858 g T (ec96553_3747_1_3537 g T)

theorem ec96553_3747_1_3800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1478 ec96553_3747_1_895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3784 g T (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_3833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_383 (ec96553_3747_1_1980 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_383 ec96553_3747_1_638 (ec96553_3747_1_1980 g T a) (ec96553_3747_1_3789 g T a)

theorem ec96553_3747_1_3836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_383) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_383 ec96553_3747_1_638 (ec96553_3747_1_1980 g T a) (ec96553_3747_1_3789 g T a)

theorem ec96553_3747_1_3837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_383) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_383 ec96553_3747_1_638 (ec96553_3747_1_1980 g T a) (ec96553_3747_1_3789 g T a)

theorem ec96553_3747_1_3839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1442 ec96553_3747_1_1898) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3799 g T (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_3840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1824) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1824 Bool.false (nat_lit 127) (ec96553_3747_1_3800 g T)

theorem ec96553_3747_1_3842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1394 ec96553_3747_1_1071) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2963 g T (ec96553_3747_1_3475 g T)

theorem ec96553_3747_1_3847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_621 (ec96553_3747_1_2507 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_621 (ec96553_3747_1_642 g) (ec96553_3747_1_2507 g T a) (ec96553_3747_1_3779 g T a)

theorem ec96553_3747_1_3848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_642 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_621 (ec96553_3747_1_642 g) (ec96553_3747_1_2507 g T a) (ec96553_3747_1_3779 g T a)

theorem ec96553_3747_1_3849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_642 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_621 (ec96553_3747_1_642 g) (ec96553_3747_1_2507 g T a) (ec96553_3747_1_3779 g T a)

theorem ec96553_3747_1_3855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_2184) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2184 Bool.false (nat_lit 127) (ec96553_3747_1_3839 g T)

theorem ec96553_3747_1_3863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_352 (ec96553_3747_1_781 g T) (ec96553_3747_1_1650 g T a) (ec96553_3747_1_3833 g T a)

theorem ec96553_3747_1_3864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_352 (ec96553_3747_1_781 g T) (ec96553_3747_1_1650 g T a) (ec96553_3747_1_3833 g T a)

theorem ec96553_3747_1_3865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_352 (ec96553_3747_1_1650 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_352 (ec96553_3747_1_781 g T) (ec96553_3747_1_1650 g T a) (ec96553_3747_1_3833 g T a)

theorem ec96553_3747_1_3870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1837 ec96553_3747_1_2269) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1837 ec96553_3747_1_2269 Bool.false Bool.false (ec96553_3747_1_3840 g T)

theorem ec96553_3747_1_3890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_311 (ec96553_3747_1_1572 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_311 (ec96553_3747_1_159 g T) (ec96553_3747_1_1572 g T a) (ec96553_3747_1_3865 g T a)

theorem ec96553_3747_1_3897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_311 (ec96553_3747_1_159 g T) (ec96553_3747_1_1572 g T a) (ec96553_3747_1_3865 g T a)

theorem ec96553_3747_1_3898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_311 (ec96553_3747_1_159 g T) (ec96553_3747_1_1572 g T a) (ec96553_3747_1_3865 g T a)

theorem ec96553_3747_1_3900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_594) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_594 (ec96553_3747_1_1221 g) (ec96553_3747_1_2468 g T a) (ec96553_3747_1_3847 g T a)

theorem ec96553_3747_1_3901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_594 (ec96553_3747_1_2468 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_594 (ec96553_3747_1_1221 g) (ec96553_3747_1_2468 g T a) (ec96553_3747_1_3847 g T a)

theorem ec96553_3747_1_3902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1221 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_594) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_594 (ec96553_3747_1_1221 g) (ec96553_3747_1_2468 g T a) (ec96553_3747_1_3847 g T a)

theorem ec96553_3747_1_3931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_240) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_240 ec96553_3747_1_468 (ec96553_3747_1_1259 g T a) (ec96553_3747_1_3890 g T a)

theorem ec96553_3747_1_3934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_240 (ec96553_3747_1_1259 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_240 ec96553_3747_1_468 (ec96553_3747_1_1259 g T a) (ec96553_3747_1_3890 g T a)

theorem ec96553_3747_1_3937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_240) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_240 ec96553_3747_1_468 (ec96553_3747_1_1259 g T a) (ec96553_3747_1_3890 g T a)

theorem ec96553_3747_1_3951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_577 (ec96553_3747_1_2444 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_577 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2444 g T a) (ec96553_3747_1_3901 g T a)

theorem ec96553_3747_1_3952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1365 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_577 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2444 g T a) (ec96553_3747_1_3901 g T a)

theorem ec96553_3747_1_3953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1365 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_577 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2444 g T a) (ec96553_3747_1_3901 g T a)

theorem ec96553_3747_1_3964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_186) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_186 (ec96553_3747_1_558 g T a) (ec96553_3747_1_712 g T) (ec96553_3747_1_3934 g T a)

theorem ec96553_3747_1_3965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_186) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_186 (ec96553_3747_1_558 g T a) (ec96553_3747_1_712 g T) (ec96553_3747_1_3934 g T a)

theorem ec96553_3747_1_3968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_186 (ec96553_3747_1_712 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_186 (ec96553_3747_1_558 g T a) (ec96553_3747_1_712 g T) (ec96553_3747_1_3934 g T a)

theorem ec96553_3747_1_3988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1237 ec96553_3747_1_1169) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3259 g T (ec96553_3747_1_3308 g T)

theorem ec96553_3747_1_4002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_115 (ec96553_3747_1_573 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_115 ec96553_3747_1_226 (ec96553_3747_1_573 g T) (ec96553_3747_1_3968 g T a)

theorem ec96553_3747_1_4006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_115 ec96553_3747_1_226 (ec96553_3747_1_573 g T) (ec96553_3747_1_3968 g T a)

theorem ec96553_3747_1_4007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_115 ec96553_3747_1_226 (ec96553_3747_1_573 g T) (ec96553_3747_1_3968 g T a)

theorem ec96553_3747_1_4021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_464 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_556) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_556 (ec96553_3747_1_464 g) (ec96553_3747_1_2423 g T a) (ec96553_3747_1_3951 g T a)

theorem ec96553_3747_1_4022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_464 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_556) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_556 (ec96553_3747_1_464 g) (ec96553_3747_1_2423 g T a) (ec96553_3747_1_3951 g T a)

theorem ec96553_3747_1_4023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_556 (ec96553_3747_1_2423 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_556 (ec96553_3747_1_464 g) (ec96553_3747_1_2423 g T a) (ec96553_3747_1_3951 g T a)

theorem ec96553_3747_1_4028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1237 ec96553_3747_1_1169) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3988 g T (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_222 g T) ec96553_3747_1_489) (Nat.add ec96553_3747_1_1398 ec96553_3747_1_898) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2961 g T (ec96553_3747_1_3720 g T)

theorem ec96553_3747_1_4048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) ec96553_3747_1_80 (ec96553_3747_1_458 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2671 g T a ec96553_3747_1_80 ec96553_3747_1_164 (ec96553_3747_1_458 g T) (ec96553_3747_1_4002 g T a)

theorem ec96553_3747_1_4049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 ec96553_3747_1_80) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a ec96553_3747_1_80 ec96553_3747_1_164 (ec96553_3747_1_458 g T) (ec96553_3747_1_4002 g T a)

theorem ec96553_3747_1_4051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 ec96553_3747_1_80) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a ec96553_3747_1_80 ec96553_3747_1_164 (ec96553_3747_1_458 g T) (ec96553_3747_1_4002 g T a)

theorem ec96553_3747_1_4064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1789) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1789 Bool.false (nat_lit 127) (ec96553_3747_1_4028 g T)

theorem ec96553_3747_1_4073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_538) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_538 (ec96553_3747_1_91 g) (ec96553_3747_1_2405 g T a) (ec96553_3747_1_4023 g T a)

theorem ec96553_3747_1_4074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_538) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_538 (ec96553_3747_1_91 g) (ec96553_3747_1_2405 g T a) (ec96553_3747_1_4023 g T a)

theorem ec96553_3747_1_4075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_538 (ec96553_3747_1_2405 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_538 (ec96553_3747_1_91 g) (ec96553_3747_1_2405 g T a) (ec96553_3747_1_4023 g T a)

theorem ec96553_3747_1_4086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2679 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18780455104)) (ec96553_3747_1_4048 g T a)

theorem ec96553_3747_1_4088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2680 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18780455104)) (ec96553_3747_1_4048 g T a)

theorem ec96553_3747_1_4107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1818 ec96553_3747_1_2349) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1818 ec96553_3747_1_2349 Bool.false Bool.false (ec96553_3747_1_4064 g T)

theorem ec96553_3747_1_4144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_514 (ec96553_3747_1_2388 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_514 (ec96553_3747_1_83 g) (ec96553_3747_1_2388 g T a) (ec96553_3747_1_4075 g T a)

theorem ec96553_3747_1_4145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_514) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_514 (ec96553_3747_1_83 g) (ec96553_3747_1_2388 g T a) (ec96553_3747_1_4075 g T a)

theorem ec96553_3747_1_4146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_514) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_514 (ec96553_3747_1_83 g) (ec96553_3747_1_2388 g T a) (ec96553_3747_1_4075 g T a)

theorem ec96553_3747_1_4151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1177 ec96553_3747_1_1129) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3352 g T (ec96553_3747_1_3414 g T)

theorem ec96553_3747_1_4175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_849 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1745 ec96553_3747_1_849) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1745 ec96553_3747_1_849 (ec96553_3747_1_4151 g T)

theorem ec96553_3747_1_4183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_358 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_490) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_490 (ec96553_3747_1_358 g) (ec96553_3747_1_2372 g T a) (ec96553_3747_1_4144 g T a)

theorem ec96553_3747_1_4184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_490 (ec96553_3747_1_2372 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_490 (ec96553_3747_1_358 g) (ec96553_3747_1_2372 g T a) (ec96553_3747_1_4144 g T a)

theorem ec96553_3747_1_4185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_358 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_490) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_490 (ec96553_3747_1_358 g) (ec96553_3747_1_2372 g T a) (ec96553_3747_1_4144 g T a)

theorem ec96553_3747_1_4191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_833 ec96553_3747_1_1329) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3750 g T (ec96553_3747_1_3056 g T)

theorem ec96553_3747_1_4210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1465 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1697 ec96553_3747_1_1465) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1697 ec96553_3747_1_1465 (ec96553_3747_1_4191 g T)

theorem ec96553_3747_1_4223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_473 (ec96553_3747_1_154 T) (ec96553_3747_1_2353 g T a) (ec96553_3747_1_4184 g T a)

theorem ec96553_3747_1_4224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_473 (ec96553_3747_1_154 T) (ec96553_3747_1_2353 g T a) (ec96553_3747_1_4184 g T a)

theorem ec96553_3747_1_4225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_473 (ec96553_3747_1_2353 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_473 (ec96553_3747_1_154 T) (ec96553_3747_1_2353 g T a) (ec96553_3747_1_4184 g T a)

theorem ec96553_3747_1_4232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_924 g) (ec96553_3747_1_154 T)) (Nat.add ec96553_3747_1_1092 ec96553_3747_1_1132) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3473 g T (ec96553_3747_1_3412 g T)

theorem ec96553_3747_1_4257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_428 (ec96553_3747_1_2297 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_428 (ec96553_3747_1_924 g) (ec96553_3747_1_2297 g T a) (ec96553_3747_1_4225 g T a)

theorem ec96553_3747_1_4258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_924 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_428) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_428 (ec96553_3747_1_924 g) (ec96553_3747_1_2297 g T a) (ec96553_3747_1_4225 g T a)

theorem ec96553_3747_1_4259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_428) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_428 (ec96553_3747_1_924 g) (ec96553_3747_1_2297 g T a) (ec96553_3747_1_4225 g T a)

theorem ec96553_3747_1_4263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1697 ec96553_3747_1_1465) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4210 g T (ec96553_3747_1_2614 g T ec96553_3747_1_764 (ec96553_3747_1_979 g T) (ec96553_3747_1_2589 g T) (ec96553_3747_1_2613 g T))

theorem ec96553_3747_1_4293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1114 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_419) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_419 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2223 g T a) (ec96553_3747_1_4257 g T a)

theorem ec96553_3747_1_4294 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_419 (ec96553_3747_1_2223 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_419 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2223 g T a) (ec96553_3747_1_4257 g T a)

theorem ec96553_3747_1_4295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1114 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_419) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_419 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2223 g T a) (ec96553_3747_1_4257 g T a)

theorem ec96553_3747_1_4314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_937 ec96553_3747_1_1163) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3658 g T (ec96553_3747_1_3359 g T)

theorem ec96553_3747_1_4323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_386) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_386 ec96553_3747_1_84 (ec96553_3747_1_2192 g T a) (ec96553_3747_1_4294 g T a)

theorem ec96553_3747_1_4324 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_386) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_386 ec96553_3747_1_84 (ec96553_3747_1_2192 g T a) (ec96553_3747_1_4294 g T a)

theorem ec96553_3747_1_4325 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_386 (ec96553_3747_1_2192 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_386 ec96553_3747_1_84 (ec96553_3747_1_2192 g T a) (ec96553_3747_1_4294 g T a)

theorem ec96553_3747_1_4343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_937 ec96553_3747_1_1163) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4314 g T (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1697 ec96553_3747_1_1465) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4263 g T (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_362 (ec96553_3747_1_2163 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_362 ec96553_3747_1_93 (ec96553_3747_1_2163 g T a) (ec96553_3747_1_4325 g T a)

theorem ec96553_3747_1_4363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_362) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_362 ec96553_3747_1_93 (ec96553_3747_1_2163 g T a) (ec96553_3747_1_4325 g T a)

theorem ec96553_3747_1_4364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_362) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_362 ec96553_3747_1_93 (ec96553_3747_1_2163 g T a) (ec96553_3747_1_4325 g T a)

theorem ec96553_3747_1_4367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 14207)) ec96553_3747_1_1670) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1670 Bool.false (nat_lit 14207) (ec96553_3747_1_4343 g T)

theorem ec96553_3747_1_4369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_2136) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2136 Bool.false (nat_lit 127) (ec96553_3747_1_4344 g T hT)

theorem ec96553_3747_1_4381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1680 ec96553_3747_1_2189) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1680 ec96553_3747_1_2189 Bool.false Bool.false (ec96553_3747_1_4367 g T)

theorem ec96553_3747_1_4386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2038 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2146 ec96553_3747_1_2038) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2146 ec96553_3747_1_2038 Bool.false Bool.false (ec96553_3747_1_4369 g T hT)

theorem ec96553_3747_1_4388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1065 ec96553_3747_1_989) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3579 g T (ec96553_3747_1_3551 g T)

theorem ec96553_3747_1_4389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1065 ec96553_3747_1_989) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4388 g T ec96553_3747_1_221

theorem ec96553_3747_1_4390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_288) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_288 ec96553_3747_1_98 (ec96553_3747_1_2132 g T a) (ec96553_3747_1_4362 g T a)

theorem ec96553_3747_1_4391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_288) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_288 ec96553_3747_1_98 (ec96553_3747_1_2132 g T a) (ec96553_3747_1_4362 g T a)

theorem ec96553_3747_1_4392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_288 (ec96553_3747_1_2132 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_288 ec96553_3747_1_98 (ec96553_3747_1_2132 g T a) (ec96553_3747_1_4362 g T a)

theorem ec96553_3747_1_4409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 14207)) ec96553_3747_1_1663) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1663 Bool.false (nat_lit 14207) (ec96553_3747_1_4389 g T)

theorem ec96553_3747_1_4418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1043 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_242) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_242 (ec96553_3747_1_1043 g T a) (ec96553_3747_1_1858 g T a) (ec96553_3747_1_4392 g T a)

theorem ec96553_3747_1_4419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1043 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_242) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_242 (ec96553_3747_1_1043 g T a) (ec96553_3747_1_1858 g T a) (ec96553_3747_1_4392 g T a)

theorem ec96553_3747_1_4420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_242 (ec96553_3747_1_1858 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_242 (ec96553_3747_1_1043 g T a) (ec96553_3747_1_1858 g T a) (ec96553_3747_1_4392 g T a)

theorem ec96553_3747_1_4422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1673 ec96553_3747_1_2319) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1673 ec96553_3747_1_2319 Bool.false Bool.false (ec96553_3747_1_4409 g T)

theorem ec96553_3747_1_4428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_172 ec96553_3747_1_1219 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_172 (ec96553_3747_1_1220 g T a) ec96553_3747_1_1219 (ec96553_3747_1_4420 g T a)

theorem ec96553_3747_1_4429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_172) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_172 (ec96553_3747_1_1220 g T a) ec96553_3747_1_1219 (ec96553_3747_1_4420 g T a)

theorem ec96553_3747_1_4430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_172) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_172 (ec96553_3747_1_1220 g T a) ec96553_3747_1_1219 (ec96553_3747_1_4420 g T a)

theorem ec96553_3747_1_4431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_959 ec96553_3747_1_942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3611 g T (ec96553_3747_1_3608 g T)

theorem ec96553_3747_1_4433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_959 ec96553_3747_1_942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4431 g T ec96553_3747_1_1050

theorem ec96553_3747_1_4440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1093 ec96553_3747_1_1854) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3479 g T (ec96553_3747_1_3798 g T)

theorem ec96553_3747_1_4441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 14207)) ec96553_3747_1_1610) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1610 Bool.false (nat_lit 14207) (ec96553_3747_1_4433 g T)

theorem ec96553_3747_1_4448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_101 ec96553_3747_1_638 ec96553_3747_1_625 (ec96553_3747_1_4428 g T a)

theorem ec96553_3747_1_4449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_101 ec96553_3747_1_625 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_101 ec96553_3747_1_638 ec96553_3747_1_625 (ec96553_3747_1_4428 g T a)

theorem ec96553_3747_1_4450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_101 ec96553_3747_1_638 ec96553_3747_1_625 (ec96553_3747_1_4428 g T a)

theorem ec96553_3747_1_4461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2071 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1620 ec96553_3747_1_2071) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1620 ec96553_3747_1_2071 Bool.false Bool.false (ec96553_3747_1_4441 g T)

theorem ec96553_3747_1_4464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1093 ec96553_3747_1_1854) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4440 g T (ec96553_3747_1_2769 g)

theorem ec96553_3747_1_4473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 ec96553_3747_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a ec96553_3747_1_44 ec96553_3747_1_468 ec96553_3747_1_296 (ec96553_3747_1_4449 g T a)

theorem ec96553_3747_1_4474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 ec96553_3747_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a ec96553_3747_1_44 ec96553_3747_1_468 ec96553_3747_1_296 (ec96553_3747_1_4449 g T a)

theorem ec96553_3747_1_4475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) ec96553_3747_1_44 ec96553_3747_1_296 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2772 g T a ec96553_3747_1_44 ec96553_3747_1_468 ec96553_3747_1_296 (ec96553_3747_1_4449 g T a)

theorem ec96553_3747_1_4481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_2113) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2113 Bool.false (nat_lit 127) (ec96553_3747_1_4464 g T)

theorem ec96553_3747_1_4496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2775 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236048)) (ec96553_3747_1_4475 g T a)

theorem ec96553_3747_1_4497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2771 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236048)) (ec96553_3747_1_4475 g T a)

theorem ec96553_3747_1_4502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2120 ec96553_3747_1_2066) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2120 ec96553_3747_1_2066 Bool.false Bool.false (ec96553_3747_1_4481 g T)

theorem ec96553_3747_1_4618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_254 g T ec96553_3747_1_489) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_897 ec96553_3747_1_1770) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3682 g T (ec96553_3747_1_4041 g T)

theorem ec96553_3747_1_4636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1066 ec96553_3747_1_1696) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3515 g T (ec96553_3747_1_4232 g T)

theorem ec96553_3747_1_4648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1745 ec96553_3747_1_849) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4175 g T (ec96553_3747_1_3716 g T)

theorem ec96553_3747_1_4649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1066 ec96553_3747_1_1696) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4636 g T (ec96553_3747_1_2820 g T hT)

theorem ec96553_3747_1_4656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1745 ec96553_3747_1_849) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4648 g T (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_4657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_2059) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2059 Bool.false (nat_lit 127) (ec96553_3747_1_4649 g T hT)

theorem ec96553_3747_1_4663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_2029) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2029 Bool.false (nat_lit 127) (ec96553_3747_1_4656 g T hT)

theorem ec96553_3747_1_4758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1680 ec96553_3747_1_2189) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4381 g T (ec96553_3747_1_3855 g T)

theorem ec96553_3747_1_4921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2146 ec96553_3747_1_2038) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4386 g T hT (ec96553_3747_1_4663 g T hT)

theorem ec96553_3747_1_4942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2120 ec96553_3747_1_2066) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4502 g T (ec96553_3747_1_4657 g T hT)

theorem ec96553_3747_1_4946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2348 ec96553_3747_1_2287) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2348 ec96553_3747_1_2287 Bool.false Bool.false (ec96553_3747_1_4942 g T hT)

theorem ec96553_3747_1_4957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1673 ec96553_3747_1_2319) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4422 g T (ec96553_3747_1_4758 g T)

theorem ec96553_3747_1_4995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1818 ec96553_3747_1_2349) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_4107 g T (ec96553_3747_1_4921 g T hT)

theorem ec96553_3747_1_4996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2434 ec96553_3747_1_2494) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2434 ec96553_3747_1_2494 Bool.false Bool.false (ec96553_3747_1_4995 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


