-- Prove2me | Definitions.hex_01.hex_de.Def_OAIQ844VE204
-- name    : OAIQ844VE204
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:13:16.280559+00:00
-- url     : https://prove2.me/theorems/01dedc19-f837-5e81-b7ef-8f9f23dc0527
-- title:
--   Definitions bundle OAIQ844VE204 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 594 declarations of OpenAI's Lean: 420 definitions and 174 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1281`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1361`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1382`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1398`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1406`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1408`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1435`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1439`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1463`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1474`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1487`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1515`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1516`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1518`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1533`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1537`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1548`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1553`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1559` and 380 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE187` and `OAIQ844VE188` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE217`, `OAIQ844VE218`, `OAIQ844VE219`, `OAIQ844VE220` and `OAIQ844VE221`.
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
import Definitions.hex_5b.hex_31.Def_OAIQ844VE187
import Definitions.hex_bb.hex_f8.Def_OAIQ844VE188

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec1702_3440_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_781

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_997 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_754

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1078 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_997

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1084 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_947

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_944

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_915

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_1077

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1078

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1095

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1084

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1088

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1175

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1195

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1273

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1264

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1333

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1339

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1408

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1375

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1398

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1474

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1439

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1438

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1487

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1486

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1548

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1530

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1516

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1547

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1518

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1515

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1553

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1639 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1641 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1662 :
    Nat :=
  ec1702_3440_1_1641 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1591

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1594

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1680 :
    Nat :=
  ec1702_3440_1_1639 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1613

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1691 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1620

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1599

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1710 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1718 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1701

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1727 :
    Nat :=
  ec1702_3440_1_1710 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1732 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1737 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1740 :
    Nat :=
  ec1702_3440_1_1718 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1741 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1691

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1745 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1662

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1777 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_12

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1755

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1785 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec1702_3440_1_1740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1792 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1737

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1797 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_1732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1798 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1744

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1803 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1806 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1741

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1759

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1823 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1734

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1829 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_12

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1838 :
    Nat :=
  ec1702_3440_1_34 ec1702_3440_1_1745

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1842 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_213

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1778

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1820

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1802

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1857 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1863 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_380

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1864 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1777

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1868 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_213

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1874 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_380

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1788

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1824

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1889 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 d t :=
  ec1702_3440_1_525 ec1702_3440_1_1588

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1896 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  ec1702_3440_1_605 ec1702_3440_1_1588

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1901 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  ec1702_3440_1_516 ec1702_3440_1_1588

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1905 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2650621)) ec1702_3440_1_1798

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1914 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1887 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1887 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1887 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_1887

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1920 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_317

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1854

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1924 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_1887 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec1702_3440_1_1887

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1933 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_317

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1934 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1874

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1938 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1939 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1943 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_1863

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1852

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1970 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1978 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1990 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1992 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1955

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2009 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_677

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2011 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_249 d) :=
  ec1702_3440_1_326 ec1702_3440_1_1812

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2015 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_266 d) :=
  ec1702_3440_1_374 ec1702_3440_1_1779

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2023 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_266 d) :=
  ec1702_3440_1_347 ec1702_3440_1_1779

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2025 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812 ec1702_3440_1_249 ec1702_3440_1_1812 :=
  ec1702_3440_1_405 ec1702_3440_1_1812

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2034 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_249 d) :=
  ec1702_3440_1_390 ec1702_3440_1_1812

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2037 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_991

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2038 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2046 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2054 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_991

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2059 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1970

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2073 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_1978

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2092 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_975

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2107 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_975

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2108 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1094

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2115 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1094

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2172 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1161

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2175 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1161

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2185 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1059

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2187 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1059

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2239 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2253 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2255 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2262 :
    Nat :=
  Nat.mul (nat_lit 65536) ec1702_3440_1_2185

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2273 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2300 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2301 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2302 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2317 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2342 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2347 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2351 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1409

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2360 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1409

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2401 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2402 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2421 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2422 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1484

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2464 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_516 (ec1702_3440_1_2213 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2469 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_591 (ec1702_3440_1_2213 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2470 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2488 :
    Nat :=
  ec1702_3440_1_1641 ec1702_3440_1_1537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2499 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_605 (ec1702_3440_1_2213 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2505 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1486

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2514 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1486

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2515 :
    Nat :=
  ec1702_3440_1_1639 ec1702_3440_1_1537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2519 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_525 (ec1702_3440_1_2213 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2527 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2500 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2500 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2500 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2500 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2531 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2500 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_2500 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2568 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2488

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2570 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2580 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2609 :
    Nat :=
  ec1702_3440_1_1710 ec1702_3440_1_1620

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2619 :
    Nat :=
  ec1702_3440_1_1718 ec1702_3440_1_1620

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2629 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2580

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2674 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2619

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2720 :
    Nat :=
  Nat.add ec1702_3440_1_1680 ec1702_3440_1_1732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2779 :
    Nat :=
  ec1702_3440_1_34 ec1702_3440_1_2720

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2793 :
    Nat :=
  Nat.add ec1702_3440_1_1727 ec1702_3440_1_1829

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2829 :
    Nat :=
  Nat.add ec1702_3440_1_1868 ec1702_3440_1_1740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2857 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3699199)) ec1702_3440_1_2793

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2897 :
    Nat :=
  Nat.add ec1702_3440_1_1803 ec1702_3440_1_1938

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2914 :
    Nat :=
  Nat.add ec1702_3440_1_1943 ec1702_3440_1_1823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2938 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_2914

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2942 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_2897

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2949 :
    Nat :=
  Nat.add ec1702_3440_1_2046 ec1702_3440_1_1785

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2992 :
    Nat :=
  Nat.add ec1702_3440_1_2175 ec1702_3440_1_1797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2994 :
    Nat :=
  Nat.add ec1702_3440_1_2073 ec1702_3440_1_1933

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3014 :
    Nat :=
  Nat.add ec1702_3440_1_1920 ec1702_3440_1_2107

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3017 :
    Nat :=
  Nat.add ec1702_3440_1_2009 ec1702_3440_1_2054

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3018 :
    Nat :=
  Nat.add ec1702_3440_1_2108 ec1702_3440_1_1934

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3026 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_2994

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3049 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3014

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3055 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_3018

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3059 :
    Nat :=
  Nat.add ec1702_3440_1_2301 ec1702_3440_1_1874

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3062 :
    Nat :=
  Nat.add ec1702_3440_1_1737 ec1702_3440_1_2422

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3069 :
    Nat :=
  Nat.add ec1702_3440_1_2037 ec1702_3440_1_2115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3090 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3096 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 271)) ec1702_3440_1_3059

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3097 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_3069

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3130 :
    Nat :=
  Nat.add ec1702_3440_1_1792 ec1702_3440_1_2568

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3132 :
    Nat :=
  Nat.add ec1702_3440_1_1777 ec1702_3440_1_2570

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3144 :
    Nat :=
  Nat.add ec1702_3440_1_2317 ec1702_3440_1_2059

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3162 :
    Nat :=
  Nat.add ec1702_3440_1_2421 ec1702_3440_1_1970

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3163 :
    Nat :=
  Nat.add ec1702_3440_1_2187 ec1702_3440_1_2239

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3164 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3174 :
    Nat :=
  ec1702_3440_1_49 ec1702_3440_1_3132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3197 :
    Nat :=
  Nat.add ec1702_3440_1_2172 ec1702_3440_1_2300

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3203 :
    Nat :=
  ec1702_3440_1_49 ec1702_3440_1_3162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3205 :
    Nat :=
  Nat.add ec1702_3440_1_2255 ec1702_3440_1_2302

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3209 :
    Nat :=
  Nat.add ec1702_3440_1_2253 ec1702_3440_1_2300

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3214 :
    Nat :=
  Nat.add ec1702_3440_1_1864 ec1702_3440_1_2674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3218 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_3197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3236 :
    Nat :=
  Nat.add ec1702_3440_1_2351 ec1702_3440_1_2273

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 ec1702_3440_1_214 ec1702_3440_1_1237 :=
  ec1702_3440_1_1889 ec1702_3440_1_214 ec1702_3440_1_182 ec1702_3440_1_1237 ec1702_3440_1_1894

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3241 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3243 :
    Nat :=
  ec1702_3440_1_33 ec1702_3440_1_3214

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3247 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3205

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3255 :
    Nat :=
  Nat.add ec1702_3440_1_1838 ec1702_3440_1_2779

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3256 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3236

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3275 :
    Nat :=
  Nat.add ec1702_3440_1_2342 ec1702_3440_1_2402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3290 :
    Nat :=
  Nat.add ec1702_3440_1_2505 ec1702_3440_1_2347

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3296 :
    Nat :=
  Nat.add ec1702_3440_1_1905 ec1702_3440_1_2857

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3310 :
    Nat :=
  ec1702_3440_1_49 ec1702_3440_1_3275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3324 :
    Nat :=
  ec1702_3440_1_49 ec1702_3440_1_3290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3328 :
    Nat :=
  Nat.add ec1702_3440_1_2038 ec1702_3440_1_2829

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3329 :
    Nat :=
  Nat.add ec1702_3440_1_2470 ec1702_3440_1_2515

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3347 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1812 ec1702_3440_1_120 ec1702_3440_1_1493 :=
  ec1702_3440_1_314 ec1702_3440_1_1812 ec1702_3440_1_120 ec1702_3440_1_182 ec1702_3440_1_1493 ec1702_3440_1_2025

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3356 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_3328

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3395 :
    Nat :=
  Nat.add ec1702_3440_1_2629 ec1702_3440_1_2609

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3411 :
    Nat :=
  Nat.add ec1702_3440_1_1990 ec1702_3440_1_2992

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3413 :
    Nat :=
  Nat.add ec1702_3440_1_1939 ec1702_3440_1_3017

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3444 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_3413

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3447 :
    Nat :=
  ec1702_3440_1_114 ec1702_3440_1_3411

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3450 :
    Nat :=
  Nat.add ec1702_3440_1_2262 ec1702_3440_1_2949

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3546 :
    Nat :=
  Nat.add ec1702_3440_1_2092 ec1702_3440_1_3163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3562 :
    Nat :=
  ec1702_3440_1_63 ec1702_3440_1_3546

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3595 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 ec1702_3440_1_96 ec1702_3440_1_581 :=
  ec1702_3440_1_1889 ec1702_3440_1_96 ec1702_3440_1_167 ec1702_3440_1_581 ec1702_3440_1_3240

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3614 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) ec1702_3440_1_214 (ec1702_3440_1_1355 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_2519 I ec_h0 ec1702_3440_1_214 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_1355 I ec_h0) (ec1702_3440_1_2469 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3648 :
    Nat :=
  Nat.add ec1702_3440_1_3329 ec1702_3440_1_2360

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3657 :
    Nat :=
  Nat.add ec1702_3440_1_2938 ec1702_3440_1_3097

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3661 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3648

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3694 :
    Nat :=
  Nat.add ec1702_3440_1_3395 ec1702_3440_1_2514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3706 :
    Nat :=
  ec1702_3440_1_49 ec1702_3440_1_3694

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3738 :
    Nat :=
  Nat.add ec1702_3440_1_3055 ec1702_3440_1_3256

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3747 :
    Nat :=
  Nat.add ec1702_3440_1_3241 ec1702_3440_1_3096

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3760 :
    Nat :=
  Nat.add ec1702_3440_1_3130 ec1702_3440_1_3255

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3766 :
    Nat :=
  Nat.add ec1702_3440_1_3247 ec1702_3440_1_3164

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3776 :
    Nat :=
  Nat.add ec1702_3440_1_3026 ec1702_3440_1_3356

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3783 :
    Nat :=
  Nat.add ec1702_3440_1_3444 ec1702_3440_1_2942

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3792 :
    Nat :=
  Nat.add ec1702_3440_1_3174 ec1702_3440_1_3310

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3803 :
    Nat :=
  Nat.add ec1702_3440_1_3243 ec1702_3440_1_3296

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3837 :
    Nat :=
  Nat.add ec1702_3440_1_3450 ec1702_3440_1_3203

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3841 :
    Nat :=
  Nat.add ec1702_3440_1_3218 ec1702_3440_1_3447

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3853 :
    Nat :=
  Nat.add ec1702_3440_1_3562 ec1702_3440_1_3049

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3865 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2213 I ec_h0) ec1702_3440_1_96 ec1702_3440_1_800 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_2519 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_800 (ec1702_3440_1_3614 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3920 :
    Nat :=
  Nat.add ec1702_3440_1_3661 ec1702_3440_1_3090

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3972 :
    Nat :=
  Nat.add ec1702_3440_1_3324 ec1702_3440_1_3706

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4096 :
    Nat :=
  Nat.add ec1702_3440_1_3657 ec1702_3440_1_3738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4126 :
    Nat :=
  Nat.add ec1702_3440_1_3776 ec1702_3440_1_3766

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4158 :
    Nat :=
  Nat.add ec1702_3440_1_3783 ec1702_3440_1_3841

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4168 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4186 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1375) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1375 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4085 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4187 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_567) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_567 (ec1702_3440_1_3624 I A C n) (ec1702_3440_1_3935 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4188 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1382) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1382 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4130 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4191 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1537) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1537 ec1702_3440_1_182 (ec1702_3440_1_4142 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4192 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1518) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1518 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_4104 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4193 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_3951 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4195 :
    Nat :=
  Nat.add ec1702_3440_1_3920 ec1702_3440_1_3747

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4197 :
    Nat :=
  Nat.add ec1702_3440_1_3837 ec1702_3440_1_3853

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4199 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1095) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_1095 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4155 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4200 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1559) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1559 ec1702_3440_1_167 (ec1702_3440_1_4156 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4201 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4028 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4202 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1398) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1398 (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_4132 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4203 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1548) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1548 (ec1702_3440_1_1697 n) (ec1702_3440_1_4128 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4209 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_4201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4212 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_997) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_997 (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_4079 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4213 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_758) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_758 ec1702_3440_1_1342 (ec1702_3440_1_4187 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4214 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4215 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4216 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4217 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4218 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1615 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4219 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4220 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4221 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4222 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4224 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4225 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4227 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4228 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4230 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4231 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4216 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4241 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u (ec1702_3440_1_3953 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4246 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_944) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_944 ec1702_3440_1_165 (ec1702_3440_1_4213 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4247 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1620) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1620 ec1702_3440_1_182 (ec1702_3440_1_4200 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4249 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_4024 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4251 :
    Nat :=
  Nat.add ec1702_3440_1_3972 ec1702_3440_1_3792

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4252 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u (ec1702_3440_1_3993 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4253 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1439) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1439 (ec1702_3440_1_1913 I A ec_h0 C) (ec1702_3440_1_4186 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4255 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ec1702_3440_1_1536 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_299 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) ↦ @of_eq_true (ec1702_3440_1_1536 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_299) (@Eq.trans.{1} Prop (ec1702_3440_1_1536 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_299) (ec1702_3440_1_1351 ec1702_3440_1_299) True (@ec1702_3440_1_4 (ec1702_3440_1_1536 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_1351 (@ec1702_3440_1_187 (ec1702_3440_1_1488 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_1298 (@Eq.{1} Real) (@Eq.trans.{1} Real (ec1702_3440_1_1488 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1075 H) ec1702_3440_1_1298 (@congrFun'.{1, 1} Real Real (ec1702_3440_1_1431 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_1075 (@congrArg.{1, 1} Real (Real → Real) (ec1702_3440_1_1139 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_299 ec1702_3440_1_582 (@Eq.trans.{1} Real (ec1702_3440_1_1139 I A ec_h0 ec_h1 ec_h2 C u) (Real.log ec1702_3440_1_891) ec1702_3440_1_299 (@congrArg.{1, 1} Real Real (ec1702_3440_1_1035 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_891 Real.log (@Eq.trans.{1} Real (ec1702_3440_1_1035 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_115 ec1702_3440_1_276) ec1702_3440_1_891 (@congrArg.{1, 1} Int Real (ec1702_3440_1_840 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_276 ec1702_3440_1_115 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.w I A ec_h0 ec_h1 ec_h2 C H u t)) (@Int.cast_one.{0} Real ec1702_3440_1_112))) Real.log_one)) H) (@zero_div.{0} Real ec1702_3440_1_350 H))) ec1702_3440_1_299) (@eq_self.{1} Real ec1702_3440_1_1298))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4259 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1088) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1088 ec1702_3440_1_167 (ec1702_3440_1_4246 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4261 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1078) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1078 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4212 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4264 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4265 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4266 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4267 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4268 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4269 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4270 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4271 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4272 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4273 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4274 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4275 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4276 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4277 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4265 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4278 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3352 I A C n) (ec1702_3440_1_4129 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4280 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1209) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1209 ec1702_3440_1_182 (ec1702_3440_1_4259 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4281 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1516) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1516 ec1702_3440_1_167 (ec1702_3440_1_4253 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4283 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3479 I A C n (ec1702_3440_1_4139 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4284 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_4159 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4288 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1474) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1474 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4202 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4290 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3512 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_4143 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4291 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u (ec1702_3440_1_4086 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4293 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_321) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4015 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4294 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1463) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1463 (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_4188 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4295 :
    Nat :=
  Nat.add ec1702_3440_1_3760 ec1702_3440_1_4096

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4297 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4249 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4300 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4308 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1591) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1591 (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_4203 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4310 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1264) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1264 (ec1702_3440_1_1296 n) (ec1702_3440_1_4280 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4311 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_315 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3995 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4312 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) ec1702_3440_1_228) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) ec1702_3440_1_228 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3996 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4313 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_4140 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4314 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4297 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4315 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1553) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1553 (ec1702_3440_1_60 n) (ec1702_3440_1_4294 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4316 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1597) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1597 ec1702_3440_1_1332 (ec1702_3440_1_4281 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4317 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_4193 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4320 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_586 (ec1702_3440_1_4311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4322 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4331 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1175) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1175 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4261 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4332 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1333) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1333 (ec1702_3440_1_60 n) (ec1702_3440_1_4310 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4335 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1515) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1515 (ec1702_3440_1_1716 I ec_h0) (ec1702_3440_1_4288 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4337 :
    Nat :=
  Nat.add ec1702_3440_1_3803 ec1702_3440_1_4126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4338 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec1702_3440_1_310) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec1702_3440_1_310 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4031 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4339 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1623) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1623 ec1702_3440_1_167 (ec1702_3440_1_4315 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4346 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4354 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3479 I A C n (ec1702_3440_1_4252 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4357 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3202 I A C n) (ec1702_3440_1_4278 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4358 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1613) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1613 ec1702_3440_1_167 (ec1702_3440_1_4335 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4359 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4313 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4361 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_4283 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4363 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1670) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1670 (ec1702_3440_1_2647 I A C n) (ec1702_3440_1_4308 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4364 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1361) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1361 (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_4332 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4365 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_4291 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4368 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4359 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4370 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1691) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1691 ec1702_3440_1_1332 (ec1702_3440_1_4339 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4373 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1250) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1250 (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_4331 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4374 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1487) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1487 (ec1702_3440_1_292 n) (ec1702_3440_1_4364 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4379 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4389 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1685) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1685 ec1702_3440_1_1332 (ec1702_3440_1_4358 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4391 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_947) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_947 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4149 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4392 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_4284 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4395 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3512 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_4317 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4398 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4365 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4403 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_4354 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4404 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1195) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_1195 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4199 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4406 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4398 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4407 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1547) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1547 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_4374 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4411 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4392 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4415 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4411 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4419 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3605 I A C n) (ec1702_3440_1_4357 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4420 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1599) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1599 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4407 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4421 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_4361 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4424 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1701) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1701 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4420 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4426 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3530 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_4398 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4427 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1335) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1335 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_4373 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4428 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2730 n (ec1702_3440_1_4419 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4432 :
    Nat :=
  Nat.add ec1702_3440_1_4195 ec1702_3440_1_4158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4433 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4421 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4434 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4426 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4435 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1674) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1674 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4316 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4436 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1408) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1408 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4427 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4437 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_4403 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4439 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1725) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1725 (ec1702_3440_1_2074 I A C n) (ec1702_3440_1_4424 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4440 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1084) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1084 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4391 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4441 :
    Nat :=
  Nat.add ec1702_3440_1_4251 ec1702_3440_1_4197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4442 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1435) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1435 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_4436 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4443 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_4437 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4449 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_1788) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_1788 (ec1702_3440_1_1354 I A C) (ec1702_3440_1_4439 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4451 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1281) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_1281 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4404 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4452 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1744) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1744 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4370 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4453 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4443 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4454 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3416 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4428 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4455 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1201) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1201 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4440 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4457 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1755) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1755 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4389 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4461 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_4433 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4466 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4478 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1460 (ec1702_3440_1_4461 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4479 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1530) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1530 (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_4442 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4480 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_1339) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_1339 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4451 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4487 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4495 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1247 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779 (Nat.add ec1702_3440_1_868 ec1702_3440_1_1262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1247 (nat_lit 0) ec1702_3440_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec1702_3440_1_2010) (ec1702_3440_1_2015 ec1702_3440_1_158 ec1702_3440_1_1247 ec1702_3440_1_688 ec1702_3440_1_2013) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2010 ec1702_3440_1_868 ec1702_3440_1_1262 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2010 ec1702_3440_1_598 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec1702_3440_1_2010 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec1702_3440_1_2010) (ec1702_3440_1_2023 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec1702_3440_1_3345) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_2010 ec1702_3440_1_446 ec1702_3440_1_1247 ec1702_3440_1_590 ec1702_3440_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2010 ec1702_3440_1_306 ec1702_3440_1_406 (nat_lit 10) (ec1702_3440_1_2015 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec1702_3440_1_3345)) (ec1702_3440_1_2023 ec1702_3440_1_158 ec1702_3440_1_1247 ec1702_3440_1_688 ec1702_3440_1_2013) ec1702_3440_1_1661))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4498 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1247 n ec1702_3440_1_4495 (ec1702_3440_1_542 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4499 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec1702_3440_1_1247) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec1702_3440_1_1247 n (ec1702_3440_1_542 I A ec_h0 ec_h2 C n H h) ec1702_3440_1_4495

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4502 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1594) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1594 (ec1702_3440_1_2596 I A C n) (ec1702_3440_1_4479 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4504 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true n (ec1702_3440_1_331 I A C) (ec1702_3440_1_627 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4506 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1273) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1273 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4455 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4518 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1759) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1759 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4435 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4522 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1305) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1305 (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_4506 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4525 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1677) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1677 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_4502 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4529 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1802) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1802 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4452 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4530 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1406) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1406 (ec1702_3440_1_1037 n) (ec1702_3440_1_4522 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4532 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1778) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1778 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4457 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4533 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1734) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1734 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4525 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4534 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1444) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1444 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4530 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4536 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1854) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1854 (ec1702_3440_1_1771 n) (ec1702_3440_1_4529 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4537 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1537 (ec1702_3440_1_4142 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1537 ec1702_3440_1_182 (ec1702_3440_1_4142 I A ec_h0 C n) (ec1702_3440_1_4214 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4543 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4555 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1824) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1824 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_4533 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4556 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4569 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1820) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1820 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4518 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4573 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1533) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1533 (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_4534 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4574 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1620 (ec1702_3440_1_4200 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1620 ec1702_3440_1_182 (ec1702_3440_1_4200 I A ec_h0 C n) (ec1702_3440_1_4266 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4576 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1596) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1596 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4573 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4578 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1843) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1843 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4532 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4580 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1852) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1852 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4569 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4585 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4600 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1681) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1681 (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_4576 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4603 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1955) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1955 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4578 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4609 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4621 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1741) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1741 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4600 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4629 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_1806) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_1806 (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_4621 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4632 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4652 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1278 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_526 (ec1702_3440_1_2213 I ec_h0) ec1702_3440_1_2617 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1278 I ec_h0) (nat_lit 0) ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_2500 I ec_h0)) (ec1702_3440_1_2464 I ec_h0 ec1702_3440_1_214 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_1355 I ec_h0) (ec1702_3440_1_2469 I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_2527 I ec_h0 ec1702_3440_1_981 ec1702_3440_1_2154 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2500 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_295 I ec_h0) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_2531 I ec_h0) (ec1702_3440_1_2499 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_800 (ec1702_3440_1_3614 I ec_h0)) (ec1702_3440_1_188 I ec_h0)) (ec1702_3440_1_2527 I ec_h0 ec1702_3440_1_847 ec1702_3440_1_1826 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2500 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_2531 I ec_h0) (ec1702_3440_1_2499 I ec_h0 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3865 I ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2500 I ec_h0) (ec1702_3440_1_963 I ec_h0) (ec1702_3440_1_1278 I ec_h0) ec1702_3440_1_1341 ec1702_3440_1_933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2500 I ec_h0) (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306 ec1702_3440_1_683 ec1702_3440_1_546 (ec1702_3440_1_2464 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_800 (ec1702_3440_1_3614 I ec_h0)) (ec1702_3440_1_2464 I ec_h0 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3865 I ec_h0))) (ec1702_3440_1_2499 I ec_h0 ec1702_3440_1_214 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_1355 I ec_h0) (ec1702_3440_1_2469 I ec_h0)) (ec1702_3440_1_1019 I ec_h0))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4653 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1484 (ec1702_3440_1_4114 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1484 ec1702_3440_1_167 (ec1702_3440_1_4114 I A ec_h0 C n) (ec1702_3440_1_4537 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4663 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1559 (ec1702_3440_1_4156 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1559 ec1702_3440_1_167 (ec1702_3440_1_4156 I A ec_h0 C n) (ec1702_3440_1_4574 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4678 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1409 (ec1702_3440_1_4089 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1409 ec1702_3440_1_165 (ec1702_3440_1_4089 I A ec_h0 C n) (ec1702_3440_1_4653 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4685 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1486 (ec1702_3440_1_4122 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1486 ec1702_3440_1_165 (ec1702_3440_1_4122 I A ec_h0 C n) (ec1702_3440_1_4663 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4694 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615 ec1702_3440_1_1337) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1337 (ec1702_3440_1_60 n) (ec1702_3440_1_4032 I A ec_h0 C) (ec1702_3440_1_4678 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4695 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1337 (ec1702_3440_1_4032 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1337 (ec1702_3440_1_60 n) (ec1702_3440_1_4032 I A ec_h0 C) (ec1702_3440_1_4678 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4703 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1386 (ec1702_3440_1_4107 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1386 (ec1702_3440_1_60 n) (ec1702_3440_1_4107 I A ec_h0 C) (ec1702_3440_1_4685 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4708 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1265 (ec1702_3440_1_3965 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1265 ec1702_3440_1_1332 (ec1702_3440_1_3965 I A ec_h0 C) (ec1702_3440_1_4695 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4717 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1308 (ec1702_3440_1_4026 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1308 ec1702_3440_1_1332 (ec1702_3440_1_4026 I A ec_h0 C) (ec1702_3440_1_4703 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4722 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1161 (ec1702_3440_1_3924 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1161 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3924 I A ec_h0 C) (ec1702_3440_1_4708 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4730 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1269 (ec1702_3440_1_3950 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1269 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3950 I A ec_h0 C) (ec1702_3440_1_4717 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4731 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_1094 (ec1702_3440_1_3830 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_1094 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3830 I A ec_h0 C) (ec1702_3440_1_4722 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4738 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1219 (ec1702_3440_1_3872 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1219 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3872 I A ec_h0 C) (ec1702_3440_1_4730 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4739 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_991 (ec1702_3440_1_3715 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_991 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3715 I A ec_h0 C) (ec1702_3440_1_4731 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4751 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_677 (ec1702_3440_1_3572 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_677 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3572 I A ec_h0 C) (ec1702_3440_1_4739 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4753 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_1059 (ec1702_3440_1_3774 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_1059 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3774 I A ec_h0 C) (ec1702_3440_1_4738 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4757 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_504 (ec1702_3440_1_3052 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_504 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3052 I A C) (ec1702_3440_1_4751 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4758 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_975 (ec1702_3440_1_3507 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_975 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3507 I A ec_h0 C) (ec1702_3440_1_4753 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4766 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_380 (ec1702_3440_1_2819 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_380 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2819 I A C) (ec1702_3440_1_4757 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4767 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615 ec1702_3440_1_380) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_380 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2819 I A C) (ec1702_3440_1_4757 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4768 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_674 (ec1702_3440_1_3248 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_674 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_3248 I A ec_h0 C) (ec1702_3440_1_4758 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4769 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (ec1702_3440_1_1278 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 ec1702_3440_1_674) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_674 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_3248 I A ec_h0 C) (ec1702_3440_1_4758 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4774 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_191 ec1702_3440_1_1879 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_191 (ec1702_3440_1_1495 I A C) ec1702_3440_1_1879 (ec1702_3440_1_4766 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4778 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_514 (ec1702_3440_1_3022 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_514 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3022 I A ec_h0 C) (ec1702_3440_1_4768 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4779 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 ec1702_3440_1_514) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_514 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3022 I A ec_h0 C) (ec1702_3440_1_4768 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4787 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615 ec1702_3440_1_102) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_102 ec1702_3440_1_1342 ec1702_3440_1_740 (ec1702_3440_1_4774 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4788 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1615 ec1702_3440_1_102) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_102 ec1702_3440_1_1342 ec1702_3440_1_740 (ec1702_3440_1_4774 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4790 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n) ec1702_3440_1_102 ec1702_3440_1_740 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4215 I A ec_h0 C n ec1702_3440_1_102 ec1702_3440_1_1342 ec1702_3440_1_740 (ec1702_3440_1_4774 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4799 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (ec1702_3440_1_2323 I A ec_h0 C) ec1702_3440_1_1938 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1803 ec1702_3440_1_1938) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4230 I A ec_h0 C n (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) ec1702_3440_1_1803 ec1702_3440_1_1938 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_191 (ec1702_3440_1_1495 I A C) ec1702_3440_1_1879 (ec1702_3440_1_4766 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4804 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3090 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3661 ec1702_3440_1_3090) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3661 ec1702_3440_1_3090 Bool.false Bool.false (ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3648 Bool.false (nat_lit 255) (ec1702_3440_1_4224 I A ec_h0 C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3329 ec1702_3440_1_2360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2470 ec1702_3440_1_2515 (ec1702_3440_1_4227 I A ec_h0 C n ec1702_3440_1_167 ec1702_3440_1_2401 (nat_lit 1) (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1484 ec1702_3440_1_167 (ec1702_3440_1_4114 I A ec_h0 C n) (ec1702_3440_1_4537 I A ec_h0 C n))) (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1537 ec1702_3440_1_182 (ec1702_3440_1_4142 I A ec_h0 C n) (ec1702_3440_1_4214 I A ec_h0 C n))) (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1409 ec1702_3440_1_165 (ec1702_3440_1_4089 I A ec_h0 C n) (ec1702_3440_1_4653 I A ec_h0 C n)) ec1702_3440_1_892))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4808 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1114111)) ec1702_3440_1_3290) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3290 Bool.false (nat_lit 1114111) (ec1702_3440_1_4270 I A ec_h0 C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2505 ec1702_3440_1_2347 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1486 ec1702_3440_1_165 (ec1702_3440_1_4122 I A ec_h0 C n) (ec1702_3440_1_4663 I A ec_h0 C n)) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1308 ec1702_3440_1_1332 (ec1702_3440_1_4026 I A ec_h0 C) (ec1702_3440_1_4703 I A ec_h0 C n)) ec1702_3440_1_1508)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4809 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2172 ec1702_3440_1_2300) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4220 I A ec_h0 C n (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) ec1702_3440_1_2172 ec1702_3440_1_2300 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1161 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3924 I A ec_h0 C) (ec1702_3440_1_4708 I A ec_h0 C n)) (ec1702_3440_1_4694 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4819 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1114111)) ec1702_3440_1_3694) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3694 Bool.false (nat_lit 1114111) (ec1702_3440_1_4270 I A ec_h0 C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3395 ec1702_3440_1_2514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2629 ec1702_3440_1_2609 (ec1702_3440_1_4276 I A ec_h0 C n ec1702_3440_1_167 ec1702_3440_1_2580 (nat_lit 1) (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1559 ec1702_3440_1_167 (ec1702_3440_1_4156 I A ec_h0 C n) (ec1702_3440_1_4574 I A ec_h0 C n))) (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1620 ec1702_3440_1_182 (ec1702_3440_1_4200 I A ec_h0 C n) (ec1702_3440_1_4266 I A ec_h0 C n))) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1486 ec1702_3440_1_165 (ec1702_3440_1_4122 I A ec_h0 C n) (ec1702_3440_1_4663 I A ec_h0 C n)) ec1702_3440_1_892)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4829 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693 ec1702_3440_1_317) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_317 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2280 I ec_h0) (ec1702_3440_1_4778 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4831 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_317 (ec1702_3440_1_2280 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_317 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2280 I ec_h0) (ec1702_3440_1_4778 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4832 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2342 ec1702_3440_1_2402) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4272 I A ec_h0 C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2342 ec1702_3440_1_2402 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1308 ec1702_3440_1_1332 (ec1702_3440_1_4026 I A ec_h0 C) (ec1702_3440_1_4703 I A ec_h0 C n)) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1386 (ec1702_3440_1_60 n) (ec1702_3440_1_4107 I A ec_h0 C) (ec1702_3440_1_4685 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4836 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1615 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4218 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13584)) (ec1702_3440_1_4790 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4837 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13584) ec1702_3440_1_1615 (ec1702_3440_1_4191 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1615 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4217 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13584)) (ec1702_3440_1_4790 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4838 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342) (Nat.mul (nat_lit 1) ec1702_3440_1_1732) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4228 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_1732 (nat_lit 1) (ec1702_3440_1_4787 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4839 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_1737) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4227 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_1737 (nat_lit 594) (ec1702_3440_1_4788 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4840 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_167 ec1702_3440_1_2422 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1737 ec1702_3440_1_2422) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4224 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_1737 ec1702_3440_1_2422 (ec1702_3440_1_4788 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4845 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2253 ec1702_3440_1_2300) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4220 I A ec_h0 C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2253 ec1702_3440_1_2300 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1265 ec1702_3440_1_1332 (ec1702_3440_1_3965 I A ec_h0 C) (ec1702_3440_1_4695 I A ec_h0 C n)) (ec1702_3440_1_4694 I A ec_h0 C n) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4864 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_213 ec1702_3440_1_1870 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_213 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_1870 (ec1702_3440_1_4831 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4865 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_295 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693 ec1702_3440_1_213) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_213 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_1870 (ec1702_3440_1_4831 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4867 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3706 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3324 ec1702_3440_1_3706) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3324 ec1702_3440_1_3706 Bool.false Bool.false (ec1702_3440_1_4808 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4869 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_1732 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1680 ec1702_3440_1_1732) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4224 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1680 ec1702_3440_1_1732 (ec1702_3440_1_4836 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4872 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_291 ec1702_3440_1_2568 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1792 ec1702_3440_1_2568) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4220 I A ec_h0 C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1792 ec1702_3440_1_2568 (ec1702_3440_1_4839 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4874 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (ec1702_3440_1_2323 I A ec_h0 C) ec1702_3440_1_2107 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1920 ec1702_3440_1_2107) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4277 I A ec_h0 C n (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) ec1702_3440_1_1920 ec1702_3440_1_2107 (ec1702_3440_1_4829 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4879 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3209) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3209 Bool.false (nat_lit 255) (ec1702_3440_1_4845 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4892 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_486 I ec_h0)) (Nat.mul (nat_lit 2) ec1702_3440_1_1842) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 58429456) ec1702_3440_1_1693 (Nat.add (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_1842) ec1702_3440_1_2046)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) ec1702_3440_1_2046 (Nat.mul (nat_lit 2) ec1702_3440_1_1842) (ec1702_3440_1_4769 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4895 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1662) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4230 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4216 I A ec_h0 C n)) (ec1702_3440_1_4837 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4896 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1662) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4895 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4906 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1693 ec1702_3440_1_12) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_12 ec1702_3440_1_1342 ec1702_3440_1_750 (ec1702_3440_1_4864 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4907 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n) ec1702_3440_1_12 ec1702_3440_1_750 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4267 I A ec_h0 C n ec1702_3440_1_12 ec1702_3440_1_1342 ec1702_3440_1_750 (ec1702_3440_1_4864 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4908 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_295 I ec_h0))) (Nat.mul (nat_lit 2) ec1702_3440_1_1842) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4276 I A ec_h0 C n (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_1842 (nat_lit 2) (ec1702_3440_1_4865 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4909 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2342 ec1702_3440_1_2402) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4832 I A ec_h0 C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4926 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3096 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3241 ec1702_3440_1_3096) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3241 ec1702_3440_1_3096 Bool.false Bool.false (ec1702_3440_1_4879 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4929 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 833)) ec1702_3440_1_1745) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_1745 Bool.true (nat_lit 833) (ec1702_3440_1_4896 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4936 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1693 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4264 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58429456)) (ec1702_3440_1_4907 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4943 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_167 ec1702_3440_1_2570 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1777 ec1702_3440_1_2570) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4270 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_1777 ec1702_3440_1_2570 (ec1702_3440_1_4906 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4944 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1114111)) ec1702_3440_1_3275) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3275 Bool.false (nat_lit 1114111) (ec1702_3440_1_4909 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4955 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_2779 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1838 ec1702_3440_1_2779) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_1838 ec1702_3440_1_2779 Bool.true Bool.false (ec1702_3440_1_4929 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4962 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec1702_3440_1_306) (Nat.mul (nat_lit 1048576) ec1702_3440_1_1740) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4274 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1740 (nat_lit 1048576) (ec1702_3440_1_4936 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4971 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1737 ec1702_3440_1_2422) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4840 I A ec_h0 C n (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1484 ec1702_3440_1_167 (ec1702_3440_1_4114 I A ec_h0 C n) (ec1702_3440_1_4537 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4972 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1737 ec1702_3440_1_2422) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4971 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4987 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1792 ec1702_3440_1_2568) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4872 I A ec_h0 C n (ec1702_3440_1_4228 I A ec_h0 C n ec1702_3440_1_182 ec1702_3440_1_2488 (nat_lit 256) (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1537 ec1702_3440_1_182 (ec1702_3440_1_4142 I A ec_h0 C n) (ec1702_3440_1_4214 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4989 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1792 ec1702_3440_1_2568) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4987 I A ec_h0 C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5006 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3062) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3062 Bool.false (nat_lit 255) (ec1702_3440_1_4972 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5007 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2301 ec1702_3440_1_1874) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4220 I A ec_h0 C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2301 ec1702_3440_1_1874 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1337 (ec1702_3440_1_60 n) (ec1702_3440_1_4032 I A ec_h0 C) (ec1702_3440_1_4678 I A ec_h0 C n)) (ec1702_3440_1_4767 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5026 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3255 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3130 ec1702_3440_1_3255) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3130 ec1702_3440_1_3255 Bool.false Bool.true (ec1702_3440_1_4989 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5069 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2172 ec1702_3440_1_2300) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4809 I A ec_h0 C n (ec1702_3440_1_1359 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_230 n (ec1702_3440_1_1503 n (ec1702_3440_1_1554 (ec1702_3440_1_526 ec1702_3440_1_1588 (ec1702_3440_1_1026 ec1702_3440_1_2346) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_165 (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec1702_3440_1_1887) (ec1702_3440_1_1901 (nat_lit 1) ec1702_3440_1_165 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec1702_3440_1_3595) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_1914 ec1702_3440_1_981 ec1702_3440_1_2346 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec1702_3440_1_1887 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_167 (nat_lit 0) ec1702_3440_1_816 ec1702_3440_1_1924 (ec1702_3440_1_1896 ec1702_3440_1_96 ec1702_3440_1_167 ec1702_3440_1_581 ec1702_3440_1_3240) ec1702_3440_1_3557) (ec1702_3440_1_1914 ec1702_3440_1_1115 ec1702_3440_1_1845 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_1887 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 (nat_lit 0) ec1702_3440_1_933 ec1702_3440_1_1924 (ec1702_3440_1_1896 ec1702_3440_1_214 ec1702_3440_1_182 ec1702_3440_1_1237 ec1702_3440_1_1894) (ec1702_3440_1_293 (ec1702_3440_1_368 ec1702_3440_1_1812 (Nat.add ec1702_3440_1_889 ec1702_3440_1_1326) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 (nat_lit 0) ec1702_3440_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec1702_3440_1_2027) (ec1702_3440_1_2011 ec1702_3440_1_120 ec1702_3440_1_182 ec1702_3440_1_1493 ec1702_3440_1_2025) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2027 ec1702_3440_1_889 ec1702_3440_1_1326 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2027 ec1702_3440_1_579 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec1702_3440_1_2027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1342 (nat_lit 0) ec1702_3440_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec1702_3440_1_2027) (ec1702_3440_1_2034 (nat_lit 1) ec1702_3440_1_1342 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec1702_3440_1_3347) ec1702_3440_1_3078)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2027 ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_534 ec1702_3440_1_715 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2027 ec1702_3440_1_1342 ec1702_3440_1_392 (nat_lit 594) (ec1702_3440_1_2011 (nat_lit 1) ec1702_3440_1_1342 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec1702_3440_1_3347)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec1702_3440_1_2027 ec1702_3440_1_182 ec1702_3440_1_631 (nat_lit 256) (ec1702_3440_1_2034 ec1702_3440_1_120 ec1702_3440_1_182 ec1702_3440_1_1493 ec1702_3440_1_2025)) ec1702_3440_1_899))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_1887 ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_1565 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec1702_3440_1_1887 ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_938 ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_1887 ec1702_3440_1_167 ec1702_3440_1_683 (nat_lit 1) (ec1702_3440_1_1901 ec1702_3440_1_96 ec1702_3440_1_167 ec1702_3440_1_581 ec1702_3440_1_3240)) (ec1702_3440_1_1901 ec1702_3440_1_214 ec1702_3440_1_182 ec1702_3440_1_1237 ec1702_3440_1_1894)) (ec1702_3440_1_1896 (nat_lit 1) ec1702_3440_1_165 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec1702_3440_1_3595) ec1702_3440_1_892)))) ec1702_3440_1_2333) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5071 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2301 ec1702_3440_1_1874) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5007 I A ec_h0 C n (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5073 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1777 ec1702_3440_1_2570) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4943 I A ec_h0 C n (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1559 ec1702_3440_1_167 (ec1702_3440_1_4156 I A ec_h0 C n) (ec1702_3440_1_4574 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5074 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1777 ec1702_3440_1_2570) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5073 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5077 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2421 ec1702_3440_1_1970) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4272 I A ec_h0 C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2421 ec1702_3440_1_1970 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1386 (ec1702_3440_1_60 n) (ec1702_3440_1_4107 I A ec_h0 C) (ec1702_3440_1_4685 I A ec_h0 C n)) (ec1702_3440_1_4779 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5098 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 15)) ec1702_3440_1_3197) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3197 Bool.false (nat_lit 15) (ec1702_3440_1_5069 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5101 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 271)) ec1702_3440_1_3059) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3059 Bool.false (nat_lit 271) (ec1702_3440_1_5071 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5106 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_1491 I A C)) (Nat.add ec1702_3440_1_2009 ec1702_3440_1_2054) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4222 I A ec_h0 C n (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_1491 I A C) ec1702_3440_1_2009 ec1702_3440_1_2054 (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_677 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3572 I A ec_h0 C) (ec1702_3440_1_4739 I A ec_h0 C n)) (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_991 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3715 I A ec_h0 C) (ec1702_3440_1_4731 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5107 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1114111)) ec1702_3440_1_3132) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3132 Bool.false (nat_lit 1114111) (ec1702_3440_1_5074 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5109 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_1491 I A C)) (Nat.add ec1702_3440_1_2187 ec1702_3440_1_2239) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4273 I A ec_h0 C n (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_1491 I A C) ec1702_3440_1_2187 ec1702_3440_1_2239 (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1059 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3774 I A ec_h0 C) (ec1702_3440_1_4738 I A ec_h0 C n)) (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_1219 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3872 I A ec_h0 C) (ec1702_3440_1_4730 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5142 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3218 ec1702_3440_1_3447) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3218 ec1702_3440_1_3447 Bool.false Bool.false (ec1702_3440_1_5098 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5152 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2421 ec1702_3440_1_1970) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5077 I A ec_h0 C n (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5162 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3310 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3174 ec1702_3440_1_3310) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3174 ec1702_3440_1_3310 Bool.false Bool.false (ec1702_3440_1_5107 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5171 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2108 ec1702_3440_1_1934) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4225 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_2108 ec1702_3440_1_1934 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_1094 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3830 I A ec_h0 C) (ec1702_3440_1_4722 I A ec_h0 C n)) (ec1702_3440_1_4228 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1874 (nat_lit 3) (ec1702_3440_1_4767 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5172 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_2108 ec1702_3440_1_1934) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5171 I A ec_h0 C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5181 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1114111)) ec1702_3440_1_3162) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4275 I A ec_h0 C n ec1702_3440_1_3162 Bool.false (nat_lit 1114111) (ec1702_3440_1_5152 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5182 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4216 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2175 ec1702_3440_1_1797) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4222 I A ec_h0 C n (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_1401 ec1702_3440_1_2175 ec1702_3440_1_1797 (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_1161 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3924 I A ec_h0 C) (ec1702_3440_1_4708 I A ec_h0 C n)) (ec1702_3440_1_4838 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5198 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 15)) ec1702_3440_1_3018) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_3018 Bool.false (nat_lit 15) (ec1702_3440_1_5172 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5266 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1803 ec1702_3440_1_1938) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4799 I A ec_h0 C n (ec1702_3440_1_4217 I A ec_h0 C n ec1702_3440_1_504 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3052 I A C) (ec1702_3440_1_4751 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5325 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2323 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_1920 ec1702_3440_1_2107) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4874 I A ec_h0 C n (ec1702_3440_1_4264 I A ec_h0 C n ec1702_3440_1_975 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3507 I A ec_h0 C) (ec1702_3440_1_4753 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5369 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1680 ec1702_3440_1_1732) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4869 I A ec_h0 C n (ec1702_3440_1_4787 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5370 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1680 ec1702_3440_1_1732) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5369 I A ec_h0 C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5379 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3324 ec1702_3440_1_3706) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4867 I A ec_h0 C n (ec1702_3440_1_4819 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5386 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 833)) ec1702_3440_1_2720) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4231 I A ec_h0 C n ec1702_3440_1_2720 Bool.false (nat_lit 833) (ec1702_3440_1_5370 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5416 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3972 ec1702_3440_1_3792) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3972 ec1702_3440_1_3792 Bool.false Bool.false (ec1702_3440_1_5379 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5419 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4265 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1278 I ec_h0) ec1702_3440_1_471) (Nat.add ec1702_3440_1_2046 ec1702_3440_1_1785) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4273 I A ec_h0 C n (ec1702_3440_1_1278 I ec_h0) ec1702_3440_1_471 ec1702_3440_1_2046 ec1702_3440_1_1785 (ec1702_3440_1_4769 I A ec_h0 C n) (ec1702_3440_1_4962 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5430 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 58429456) ec1702_3440_1_1693 (Nat.add (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_1842) ec1702_3440_1_2046)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4892 I A ec_h0 C n (ec1702_3440_1_4908 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5431 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 58429456) ec1702_3440_1_1693 (Nat.add (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_1842) ec1702_3440_1_2046)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5430 I A ec_h0 C n (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5432 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5431 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5434 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58429456) ec1702_3440_1_1693 (ec1702_3440_1_4247 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4337 ec1702_3440_1_4441) Bool.true → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_486 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5432 I A ec_h0 C n Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5453 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3661 ec1702_3440_1_3090) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4804 I A ec_h0 C n (ec1702_3440_1_5006 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5477 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_2224 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1939 ec1702_3440_1_3017) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4225 I A ec_h0 C n (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_2224 I A ec_h0 C) ec1702_3440_1_1939 ec1702_3440_1_3017 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_504 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3052 I A C) (ec1702_3440_1_4751 I A ec_h0 C n)) (ec1702_3440_1_5106 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5482 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_3747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3920 ec1702_3440_1_3747) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3920 ec1702_3440_1_3747 Bool.false Bool.false (ec1702_3440_1_5453 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5488 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_2224 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2092 ec1702_3440_1_3163) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4271 I A ec_h0 C n (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_2224 I A ec_h0 C) ec1702_3440_1_2092 ec1702_3440_1_3163 (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_975 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3507 I A ec_h0 C) (ec1702_3440_1_4753 I A ec_h0 C n)) (ec1702_3440_1_5109 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5502 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1313 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1990 ec1702_3440_1_2992) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4220 I A ec_h0 C n (ec1702_3440_1_1313 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_1401) ec1702_3440_1_1990 ec1702_3440_1_2992 (ec1702_3440_1_4218 I A ec_h0 C n ec1702_3440_1_677 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3572 I A ec_h0 C) (ec1702_3440_1_4739 I A ec_h0 C n)) (ec1702_3440_1_5182 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5557 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3241 ec1702_3440_1_3096) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4926 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5101 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5595 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3174 ec1702_3440_1_3310) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5162 I A ec_h0 C n (ec1702_3440_1_4944 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5682 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1313 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1278 I ec_h0) ec1702_3440_1_471) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2262 ec1702_3440_1_2949) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4277 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1313 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1278 I ec_h0) ec1702_3440_1_471) ec1702_3440_1_2262 ec1702_3440_1_2949 (ec1702_3440_1_4276 I A ec_h0 C n (ec1702_3440_1_1313 I ec_h0) ec1702_3440_1_2185 (nat_lit 65536) (ec1702_3440_1_4268 I A ec_h0 C n ec1702_3440_1_1059 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3774 I A ec_h0 C) (ec1702_3440_1_4738 I A ec_h0 C n))) (ec1702_3440_1_5419 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5735 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_2262 ec1702_3440_1_2949) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5682 I A ec_h0 C n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_1278 I ec_h0)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_4652 I ec_h0)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5742 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_1838 ec1702_3440_1_2779) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4955 I A ec_h0 C n (ec1702_3440_1_5386 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5750 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3450 ec1702_3440_1_3203) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3450 ec1702_3440_1_3203 Bool.true Bool.false (ec1702_3440_1_5735 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6010 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3130 ec1702_3440_1_3255) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5026 I A ec_h0 C n (ec1702_3440_1_5742 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6026 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_4096 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3760 ec1702_3440_1_4096) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_3760 ec1702_3440_1_4096 Bool.true Bool.false (ec1702_3440_1_6010 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6045 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3972 ec1702_3440_1_3792) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5416 I A ec_h0 C n (ec1702_3440_1_5595 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6048 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3450 ec1702_3440_1_3203) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5750 I A ec_h0 C n (ec1702_3440_1_5181 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6052 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_3920 ec1702_3440_1_3747) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5482 I A ec_h0 C n (ec1702_3440_1_5557 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6061 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_4197 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_4251 ec1702_3440_1_4197) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_4251 ec1702_3440_1_4197 Bool.false Bool.true (ec1702_3440_1_6045 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6067 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) ec1702_3440_1_3853 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4265 I A ec_h0 C n) (Nat.add ec1702_3440_1_3837 ec1702_3440_1_3853) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4269 I A ec_h0 C n ec1702_3440_1_3837 ec1702_3440_1_3853 Bool.true Bool.true (ec1702_3440_1_6048 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6073 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) ec1702_3440_1_4158 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4216 I A ec_h0 C n) (Nat.add ec1702_3440_1_4195 ec1702_3440_1_4158) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4221 I A ec_h0 C n ec1702_3440_1_4195 ec1702_3440_1_4158 Bool.false Bool.true (ec1702_3440_1_6052 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6537 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2283 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6557 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1799 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6558 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1822 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6560 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3779 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6580 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1412 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6582 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1429 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6583 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1495 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6584 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1420 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6586 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1507 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6587 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1847 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6589 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4168 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6590 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1880 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6591 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_378) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3768 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6592 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1949 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6594 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2618 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6598 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2891 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6599 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213696) ec1702_3440_1_84) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3963 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6607 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3944 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6609 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4320 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6613 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3942 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6616 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3961 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6618 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4057 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6622 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3956 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6623 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3857 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6624 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3940 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6626 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3976 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6632 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3984 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6633 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3849 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6636 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4322 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6638 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3091 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6642 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3842 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6650 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3946 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6658 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3966 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6668 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4063 I A ec_h0 C n

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end


