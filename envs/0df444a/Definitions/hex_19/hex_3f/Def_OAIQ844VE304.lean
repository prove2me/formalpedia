-- Prove2me | Definitions.hex_19.hex_3f.Def_OAIQ844VE304
-- name    : OAIQ844VE304
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:23.078525+00:00
-- url     : https://prove2.me/theorems/193f87c3-6145-5c93-b66f-e09e8c269fea
-- title:
--   Definitions bundle OAIQ844VE304 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 120 declarations of OpenAI's Lean: 38 definitions and 82 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1675`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1681`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1071`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_356`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_458`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_690`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_686`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_687`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_866`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_876`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_411`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_421`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_437`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_445`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_453`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_463`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_476`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_489`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_496`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_507`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_522`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_545`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_555`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_583`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_459`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE291`, `OAIQ844VE292`, `OAIQ844VE293` and `OAIQ844VE297` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE322`, `OAIQ844VE323`, `OAIQ844VE325`, `OAIQ844VE327` and `OAIQ844VE328`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_6f.hex_d3.Def_OAIQ844VE292
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_66.hex_df.Def_OAIQ844VE297

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec27162_7006_1_1675 :
    Nat :=
  Nat.add ec27162_7006_1_1349 ec27162_7006_1_1359

omit g in
@[reducible] noncomputable def ec27162_7006_1_1681 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1675

omit g in
@[reducible] noncomputable def ec27162_7006_1_1907 :
    Nat :=
  Nat.add ec27162_7006_1_1681 ec27162_7006_1_1771

omit g in
@[reducible] noncomputable def ec27162_7006_1_2053 :
    Nat :=
  Nat.add ec27162_7006_1_1907 ec27162_7006_1_1938

omit g in
@[reducible] noncomputable def ec27162_7006_1_2143 :
    Nat :=
  Nat.add ec27162_7006_1_2053 ec27162_7006_1_2086

omit g in
theorem ec27162_7006_1_2166 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1959 B K (ec27162_7006_1_1501 B K (ec27162_7006_1_1918 B K (ec27162_7006_1_2139 A D κ H c B K g)) (ec27162_7006_1_2075 B K))

omit g in
theorem ec27162_7006_1_2174 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_7006_1_1387 H B K).1 (ec27162_7006_1_1478 B K (ec27162_7006_1_2166 A D κ H c B K g) (ec27162_7006_1_981 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_594 H K) (ec27162_7006_1_753 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_515 H K) (ec27162_7006_1_594 H K) (ec27162_7006_1_974 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_7006_1_594 H K) (ec27162_7006_1_515 H K) (ec27162_7006_1_517 H K))) (ec27162_7006_1_1335 H K))

omit g in
theorem ec27162_7006_1_2175 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_1434 H B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_1527 A D κ H c B K S))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1434 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1527 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_174 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_2174 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2197 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_1161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_588 ec27162_7006_1_1161) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1834 A D κ H c B K S ec27162_7006_1_588 ec27162_7006_1_1161 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1829 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1449 H B K) (nat_lit 0) ec27162_7006_1_402 (ec27162_7006_1_1835 A D κ H c B K S) (ec27162_7006_1_1831 A D κ H c B K S ec27162_7006_1_27 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1574 A D κ H c B K S) (ec27162_7006_1_2047 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1449 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1446 H B K) (ec27162_7006_1_2174 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1374 H B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1827 H B K))))

omit g in
theorem ec27162_7006_1_2692 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1079 ec27162_7006_1_947) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2660 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_7006_1_979 B K) (ec27162_7006_1_1129 B K) (ec27162_7006_1_981 B K) (ec27162_7006_1_2166 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2700 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1453 ec27162_7006_1_1563) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1453 ec27162_7006_1_1563 Bool.false Bool.false (ec27162_7006_1_2692 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2704 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1540 ec27162_7006_1_982) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2690 A D κ H c B K S (ec27162_7006_1_383 B K (ec27162_7006_1_2139 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2715 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1487 ec27162_7006_1_1085) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2583 A D κ H c B K S (ec27162_7006_1_2312 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2722 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1487 ec27162_7006_1_1085) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2715 A D κ H c B K S (ec27162_7006_1_1608 B K (ec27162_7006_1_2139 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2725 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1783 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1683 ec27162_7006_1_1783) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1683 ec27162_7006_1_1783 Bool.false Bool.false (ec27162_7006_1_2722 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2759 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1748 ec27162_7006_1_1693) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2467 A D κ H c B K S g (ec27162_7006_1_2704 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2775 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1396 ec27162_7006_1_914) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2758 A D κ H c B K S ((ec27162_7006_1_1424 H B K).2.2.2.2.2.1 (ec27162_7006_1_2174 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2836 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1453 ec27162_7006_1_1563) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2700 A D κ H c B K S g (ec27162_7006_1_2775 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2837 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1684 ec27162_7006_1_1908) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2726 A D κ H c B K S g (ec27162_7006_1_2759 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2844 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1683 ec27162_7006_1_1783) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2725 A D κ H c B K S g (ec27162_7006_1_2836 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2845 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1916 ec27162_7006_1_1912) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1916 ec27162_7006_1_1912 Bool.false Bool.false (ec27162_7006_1_2844 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2911 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1916 ec27162_7006_1_1912) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2845 A D κ H c B K S g

omit g in
theorem ec27162_7006_1_2913 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_1161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_588 ec27162_7006_1_1161) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2197 A D κ H c B K S g

omit g in
theorem ec27162_7006_1_2914 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_1434 H B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_1527 A D κ H c B K S))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1434 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1527 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2175 A D κ H c B K S g

omit g in
theorem ec27162_7006_1_2915 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1684 ec27162_7006_1_1908) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2837 A D κ H c B K S g

omit g in
@[reducible] noncomputable def ec27162_8072_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_195

omit g in
@[reducible] noncomputable def ec27162_8072_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_195

omit g in
@[reducible] noncomputable def ec27162_8072_1_356 :
    Nat :=
  ec27162_8072_1_256 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_458 :
    Nat :=
  ec27162_8072_1_278 ec27162_8072_1_79

omit g in
@[reducible] noncomputable def ec27162_8072_1_541 :
    Nat :=
  ec27162_8072_1_256 ec27162_8072_1_79

omit g in
@[reducible] noncomputable def ec27162_8072_1_690 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_458

omit g in
@[reducible] noncomputable def ec27162_8072_1_1071 :
    Nat :=
  Nat.add ec27162_8072_1_356 ec27162_8072_1_541

omit g in
theorem ec27162_8072_1_1273 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) ec27162_8072_1_195 (ec27162_8072_1_1143 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)

omit g in
theorem ec27162_8072_1_1274 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_195 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)

omit g in
theorem ec27162_8072_1_1277 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_195 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)

omit g in
theorem ec27162_8072_1_1282 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1276 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_1276 K)

omit g in
theorem ec27162_8072_1_1470 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)

omit g in
theorem ec27162_8072_1_1476 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)

omit g in
theorem ec27162_8072_1_1491 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1483 H K)

omit g in
theorem ec27162_8072_1_1502 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1473 H K)

omit g in
theorem ec27162_8072_1_2087 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) ec27162_8072_1_79 (ec27162_8072_1_741 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) ec27162_8072_1_79 (ec27162_8072_1_111 K) (ec27162_8072_1_741 K) (ec27162_8072_1_1273 K)

omit g in
theorem ec27162_8072_1_3507 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_1491 H K

omit g in
theorem ec27162_8072_1_3524 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_1502 H K

omit g in
theorem ec27162_8072_1_3794 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_3507 H K

omit g in
theorem ec27162_8072_1_3879 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_3524 H K

omit g in
theorem ec27162_8072_1_4049 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_3794 H K

omit g in
theorem ec27162_8072_1_4125 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_3879 H K

omit g in
theorem ec27162_8072_1_4495 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4125 H K

omit g in
theorem ec27162_8072_1_4554 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4049 H K

omit g in
theorem ec27162_8072_1_4743 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4495 H K

omit g in
theorem ec27162_8072_1_4796 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4554 H K

omit g in
theorem ec27162_8072_1_5063 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4743 H K

omit g in
theorem ec27162_8072_1_5154 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_4796 H K

omit g in
theorem ec27162_8072_1_5362 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5154 H K

omit g in
theorem ec27162_8072_1_5431 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5063 H K

omit g in
theorem ec27162_8072_1_5619 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5431 H K

omit g in
theorem ec27162_8072_1_5629 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5362 H K

omit g in
theorem ec27162_8072_1_6057 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5629 H K

omit g in
theorem ec27162_8072_1_6131 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_5619 H K

omit g in
theorem ec27162_8072_1_6202 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6057 H K

omit g in
theorem ec27162_8072_1_6249 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6131 H K

omit g in
theorem ec27162_8072_1_6433 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6202 H K

omit g in
theorem ec27162_8072_1_6478 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6249 H K

omit g in
theorem ec27162_8072_1_6606 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6478 H K

omit g in
theorem ec27162_8072_1_6632 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6433 H K

omit g in
theorem ec27162_8072_1_6835 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6632 H K

omit g in
theorem ec27162_8072_1_6858 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6606 H K

omit g in
theorem ec27162_8072_1_6984 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6835 H K

omit g in
theorem ec27162_8072_1_7050 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6858 H K

omit g in
theorem ec27162_8072_1_7206 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_6984 H K

omit g in
theorem ec27162_8072_1_7278 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_7050 H K

omit g in
theorem ec27162_8072_1_7398 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_7206 H K

omit g in
theorem ec27162_8072_1_7445 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_7278 H K

omit g in
theorem ec27162_8072_1_7589 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1473 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_7445 H K

omit g in
theorem ec27162_8072_1_7619 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1483 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ ec27162_8072_1_7398 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_4418_1_686 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671

@[reducible] noncomputable def ec24948_4418_1_687 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671

theorem ec24948_4418_1_818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_4418_1_688 g) ec24948_4418_1_325) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_4418_1_688 g) ec24948_4418_1_325) b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_4418_1_46 (ec24948_4418_1_688 g) ec24948_4418_1_325

@[reducible] noncomputable def ec24948_4418_1_866 :
    Nat :=
  ec24948_4418_1_687 ec24948_4418_1_449

@[reducible] noncomputable def ec24948_4418_1_876 :
    Nat :=
  ec24948_4418_1_686 ec24948_4418_1_472

theorem ec24948_4418_1_977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec24948_4418_1_29) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring))) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @mul_pos.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_4418_1_29 (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (Real.exp_pos (ec24948_4418_1_550 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)

theorem ec24948_4418_1_1042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring (ec24948_4418_1_1034 g)

theorem ec24948_4418_1_1043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring (ec24948_4418_1_1034 g)

theorem ec24948_4418_1_1093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_4418_1_323 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) ec24948_4418_1_323) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring (ec24948_4418_1_1034 g) ec24948_4418_1_323

theorem ec24948_4418_1_1117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1109 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_4418_1_1109 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_11 (ec24948_4418_1_1109 g)

theorem ec24948_4418_1_1217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (ec24948_4418_1_688 g) (ec24948_4418_1_1110 g) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1110 g) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_688 g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring (ec24948_4418_1_688 g) (ec24948_4418_1_1110 g)

theorem ec24948_4418_1_1234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1228 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_4418_1_1228 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_11 (ec24948_4418_1_1228 g)

theorem ec24948_4418_1_1235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1228 g) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1228 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_4418_1_19 (ec24948_4418_1_1228 g)

theorem ec24948_4418_1_1461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_688 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1034 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_4418_1_53 (ec24948_4418_1_1034 g) (ec24948_4418_1_688 g) ec24948_4418_1_325 ec24948_4418_1_374 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_4418_1_1034 g) (ec24948_4418_1_1034 g)) (@Eq.{1} Real (ec24948_4418_1_1034 g) (ec24948_4418_1_1034 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_4418_1_1034 g) (ec24948_4418_1_1034 g)) (@Eq.{1} Real (ec24948_4418_1_1034 g) (ec24948_4418_1_1034 g))) (ec24948_4418_1_516 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_4418_1_1034 g) (ec24948_4418_1_985 g _a)) ec24948_4418_1_659)) (@Eq.refl.{1} Real (ec24948_4418_1_1034 g)))

theorem ec24948_4418_1_1525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_688 g) ec24948_4418_1_158) (ec24948_4418_1_1228 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_4418_1_1217 g ec24948_4418_1_158 ec24948_4418_1_990 (ec24948_4418_1_1228 g) (ec24948_4418_1_1461 g) (@ec24948_4418_1_53 ec24948_4418_1_856 ec24948_4418_1_158 ec24948_4418_1_325 ec24948_4418_1_374 (@Eq.mpr.{0} (@Eq.{1} Real ec24948_4418_1_856 ec24948_4418_1_856) (@Eq.{1} Real ec24948_4418_1_856 ec24948_4418_1_856) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real ec24948_4418_1_856 ec24948_4418_1_856) (@Eq.{1} Real ec24948_4418_1_856 ec24948_4418_1_856)) (ec24948_4418_1_516 (fun (_a : Real) ↦ @Eq.{1} Real ec24948_4418_1_856 (ec24948_4418_1_750 _a)) ec24948_4418_1_659)) (@Eq.refl.{1} Real ec24948_4418_1_856))) (@ec24948_4418_1_1093 g ec24948_4418_1_990 (ec24948_4418_1_1228 g) ec24948_4418_1_323 (ec24948_4418_1_1228 g) (@ec24948_4418_1_1043 g ec24948_4418_1_856 ec24948_4418_1_323 (ec24948_4418_1_1176 g) ec24948_4418_1_323 (ec24948_4418_1_1228 g) (@ec24948_4418_1_397 ec24948_4418_1_856 ec24948_4418_1_856 (ec24948_4418_1_688 g) ec24948_4418_1_325 (@Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring ec24948_4418_1_328 ec24948_4418_1_328 ec24948_4418_1_328 ec24948_4418_1_158 ec24948_4418_1_325 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_4418_1_492 ec24948_4418_1_328) (nat_lit 1) ec24948_4418_1_243 (@ec24948_4418_1_545 ec24948_4418_1_328 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec24948_4418_1_430 ec24948_4418_1_324 ec24948_4418_1_324 (@Eq.refl.{1} Nat (nat_lit 1)))))) (ec24948_4418_1_1042 g) (ec24948_4418_1_1234 g)) (ec24948_4418_1_38 ec24948_4418_1_990) (ec24948_4418_1_1234 g))

theorem ec24948_4418_1_1885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1884 g z i) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec24948_4418_1_1884 g z i)) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec24948_4418_1_47 (ec24948_4418_1_1884 g z i)

theorem ec24948_4418_1_1893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {b b' c : Real}, @Eq.{1} Real (ec24948_4418_1_1877 g z i) (ec24948_4418_1_1888 g z i) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1888 g z i) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1877 g z i) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec24948_4418_1_8 (ec24948_4418_1_1877 g z i) (ec24948_4418_1_1888 g z i)

theorem ec24948_4418_1_1894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_4418_1_1876 g z i) ec24948_4418_1_121) (ec24948_4418_1_1888 g z i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec24948_4418_1_8 (ec24948_4418_1_1876 g z i) (ec24948_4418_1_1884 g z i) ec24948_4418_1_121 ec24948_4418_1_627 (ec24948_4418_1_1888 g z i) (@ec24948_4418_1_53 (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1876 g z i) ec24948_4418_1_325 ec24948_4418_1_374 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1880 g z i)) (@Eq.{1} Real (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1880 g z i)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1880 g z i)) (@Eq.{1} Real (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1880 g z i))) (ec24948_4418_1_516 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1878 g z i _a)) ec24948_4418_1_659)) (@Eq.refl.{1} Real (ec24948_4418_1_1880 g z i)))) ec24948_4418_1_552 (@ec24948_4418_1_19 (ec24948_4418_1_1884 g z i) ec24948_4418_1_323 (ec24948_4418_1_1884 g z i) ec24948_4418_1_328 (ec24948_4418_1_11 (ec24948_4418_1_1884 g z i)))

theorem ec24948_4418_1_1895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) (ec24948_4418_1_793 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) (ec24948_4418_1_793 g)) (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) (ec24948_4418_1_808 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) (ec24948_4418_1_793 g)) (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) (ec24948_4418_1_808 g))) (@ec24948_4418_1_10 (ec24948_4418_1_793 g) (ec24948_4418_1_808 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_4418_1_1877 g z i) _a) (Real.exp_add (ec24948_4418_1_672 g) ec24948_4418_1_121))) (@Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec24948_4418_1_1881 g z i) (ec24948_4418_1_1877 g z i) (ec24948_4418_1_1206 g) (ec24948_4418_1_808 g) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec24948_4418_1_86 ec24948_4418_1_83 (ec24948_4418_1_1877 g z i) (ec24948_4418_1_1022 g) (ec24948_4418_1_923 g) (ec24948_4418_1_855 g) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec24948_4418_1_86 ec24948_4418_1_83 (ec24948_4418_1_1876 g z i) (ec24948_4418_1_688 g) ec24948_4418_1_121 (ec24948_4418_1_688 g) (hz i) (@Real.one_le_exp (ec24948_4418_1_672 g) (@ec24948_4418_1_280 (ec24948_4418_1_672 g) (ec24948_4418_1_977 g)))) (@Mathlib.Tactic.LinearCombination.mul_const_le.{0} Real ec24948_4418_1_439 ec24948_4418_1_158 Real.semiring Real.partialOrder Real.instIsOrderedRing (Real.add_one_le_exp ec24948_4418_1_121) (ec24948_4418_1_688 g) (@le_of_lt.{0} Real Real.instPreorder ec24948_4418_1_114 (ec24948_4418_1_688 g) (Real.exp_pos (ec24948_4418_1_672 g))))) (@Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec24948_4418_1_1882 g z i) (ec24948_4418_1_1890 g z i) (@Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec24948_4418_1_29) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_4418_1_1882 g z i) (ec24948_4418_1_1890 g z i)) ec24948_4418_1_323 ec24948_4418_1_323 ec24948_4418_1_409 (@Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing (ec24948_4418_1_1882 g z i) (ec24948_4418_1_1891 g z i) (ec24948_4418_1_1890 g z i) (ec24948_4418_1_1891 g z i) ec24948_4418_1_323 (@ec24948_4418_1_1893 g z i (ec24948_4418_1_1206 g) (ec24948_4418_1_1318 g) (ec24948_4418_1_1891 g z i) (ec24948_4418_1_1894 g z i) (@ec24948_4418_1_8 (ec24948_4418_1_1022 g) (ec24948_4418_1_1109 g) (ec24948_4418_1_855 g) (ec24948_4418_1_1228 g) (ec24948_4418_1_1318 g) (@ec24948_4418_1_8 (ec24948_4418_1_688 g) (ec24948_4418_1_1110 g) (ec24948_4418_1_688 g) (ec24948_4418_1_1110 g) (ec24948_4418_1_1109 g) (ec24948_4418_1_1461 g) (ec24948_4418_1_1461 g) (@ec24948_4418_1_15 (ec24948_4418_1_1034 g) ec24948_4418_1_323 (ec24948_4418_1_1034 g) ec24948_4418_1_323 (ec24948_4418_1_1032 g) ec24948_4418_1_323 (@Mathlib.Tactic.Ring.Common.add_overlap_pf.{0} Real Real.instCommSemiring ec24948_4418_1_328 ec24948_4418_1_328 ec24948_4418_1_329 (ec24948_4418_1_688 g) ec24948_4418_1_325 ec24948_4418_1_1177) ec24948_4418_1_389)) (ec24948_4418_1_1525 g) (@ec24948_4418_1_388 (ec24948_4418_1_1228 g) (ec24948_4418_1_1228 g) (ec24948_4418_1_1032 g) (ec24948_4418_1_41 (ec24948_4418_1_1228 g)))) (@ec24948_4418_1_1885 g z i (ec24948_4418_1_1318 g) (ec24948_4418_1_1887 g z i) ec24948_4418_1_328 (@ec24948_4418_1_388 (ec24948_4418_1_1318 g) (ec24948_4418_1_1318 g) (ec24948_4418_1_1880 g z i) (ec24948_4418_1_41 (ec24948_4418_1_1318 g))))) (@ec24948_4418_1_8 (ec24948_4418_1_808 g) (ec24948_4418_1_1228 g) (ec24948_4418_1_1881 g z i) (ec24948_4418_1_1892 g z i) (ec24948_4418_1_1891 g z i) (ec24948_4418_1_1525 g) (@ec24948_4418_1_1893 g z i (ec24948_4418_1_923 g) (ec24948_4418_1_1109 g) (ec24948_4418_1_1892 g z i) (ec24948_4418_1_1894 g z i) (@ec24948_4418_1_1217 g ec24948_4418_1_439 ec24948_4418_1_631 (ec24948_4418_1_1109 g) (ec24948_4418_1_1461 g) (@ec24948_4418_1_8 ec24948_4418_1_121 ec24948_4418_1_627 ec24948_4418_1_121 ec24948_4418_1_627 ec24948_4418_1_631 ec24948_4418_1_552 ec24948_4418_1_552 (@ec24948_4418_1_15 ec24948_4418_1_328 ec24948_4418_1_323 ec24948_4418_1_328 ec24948_4418_1_323 ec24948_4418_1_329 ec24948_4418_1_323 ec24948_4418_1_1177 ec24948_4418_1_389)) (@ec24948_4418_1_1093 g ec24948_4418_1_631 (ec24948_4418_1_1109 g) ec24948_4418_1_323 (ec24948_4418_1_1109 g) (@ec24948_4418_1_1043 g ec24948_4418_1_329 ec24948_4418_1_323 (ec24948_4418_1_1032 g) ec24948_4418_1_323 (ec24948_4418_1_1109 g) (@ec24948_4418_1_397 ec24948_4418_1_329 ec24948_4418_1_329 (ec24948_4418_1_688 g) ec24948_4418_1_325 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_4418_1_492 ec24948_4418_1_329) (nat_lit 2) ec24948_4418_1_243 (@ec24948_4418_1_545 ec24948_4418_1_329 (nat_lit 1) (nat_lit 2) (nat_lit 2) ec24948_4418_1_430 ec24948_4418_1_324 ec24948_4418_1_321 ec24948_4418_1_44))) (ec24948_4418_1_1042 g) (ec24948_4418_1_1117 g)) (ec24948_4418_1_38 ec24948_4418_1_631) (ec24948_4418_1_1117 g))) (@ec24948_4418_1_1885 g z i (ec24948_4418_1_1109 g) (ec24948_4418_1_1886 g z i) ec24948_4418_1_328 (@ec24948_4418_1_388 (ec24948_4418_1_1109 g) (ec24948_4418_1_1109 g) (ec24948_4418_1_1880 g z i) (ec24948_4418_1_41 (ec24948_4418_1_1109 g))))) (@ec24948_4418_1_1235 g (ec24948_4418_1_1886 g z i) (ec24948_4418_1_1887 g z i) ec24948_4418_1_328 (@ec24948_4418_1_1235 g (ec24948_4418_1_1109 g) (ec24948_4418_1_1318 g) (ec24948_4418_1_1880 g z i) (@ec24948_4418_1_1235 g ec24948_4418_1_323 (ec24948_4418_1_1228 g) (ec24948_4418_1_1032 g) (ec24948_4418_1_1234 g))))) (@Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing (ec24948_4418_1_1891 g z i) (ec24948_4418_1_1891 g z i) (ec24948_4418_1_344 ec24948_4418_1_260 (ec24948_4418_1_1889 g z i)) ec24948_4418_1_323 (@ec24948_4418_1_52 ec24948_4418_1_328 (ec24948_4418_1_1887 g z i) ec24948_4418_1_260 (ec24948_4418_1_1889 g z i) ec24948_4418_1_1187 (@ec24948_4418_1_52 (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1318 g) (ec24948_4418_1_1879 g z i) (ec24948_4418_1_1315 g) (@ec24948_4418_1_46 (ec24948_4418_1_1876 g z i) ec24948_4418_1_325 ec24948_4418_1_328 ec24948_4418_1_260 ec24948_4418_1_1187) (@ec24948_4418_1_52 (ec24948_4418_1_1032 g) (ec24948_4418_1_1228 g) (ec24948_4418_1_1027 g) (ec24948_4418_1_1221 g) (@ec24948_4418_1_818 g ec24948_4418_1_329 ec24948_4418_1_249 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_4418_1_465 ec24948_4418_1_329) (Int.negOfNat (nat_lit 2)) ec24948_4418_1_123 (@ec24948_4418_1_527 ec24948_4418_1_329 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) ec24948_4418_1_487 ec24948_4418_1_585 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 2)))))) (@ec24948_4418_1_52 (ec24948_4418_1_1176 g) ec24948_4418_1_323 (ec24948_4418_1_1173 g) ec24948_4418_1_323 (@ec24948_4418_1_818 g ec24948_4418_1_856 ec24948_4418_1_834 (@ec24948_4418_1_46 ec24948_4418_1_158 ec24948_4418_1_325 ec24948_4418_1_328 ec24948_4418_1_260 ec24948_4418_1_1187)) (@Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing))))) (@ec24948_4418_1_2 ec24948_4418_1_328 (ec24948_4418_1_1887 g z i) ec24948_4418_1_260 (ec24948_4418_1_1889 g z i) ec24948_4418_1_323 ec24948_4418_1_1204 (@ec24948_4418_1_2 (ec24948_4418_1_1880 g z i) (ec24948_4418_1_1318 g) (ec24948_4418_1_1879 g z i) (ec24948_4418_1_1315 g) ec24948_4418_1_323 (ec24948_4418_1_493 (ec24948_4418_1_1876 g z i) ec24948_4418_1_325 ec24948_4418_1_1204) (@ec24948_4418_1_2 (ec24948_4418_1_1032 g) (ec24948_4418_1_1228 g) (ec24948_4418_1_1027 g) (ec24948_4418_1_1221 g) ec24948_4418_1_323 (@ec24948_4418_1_45 ec24948_4418_1_329 ec24948_4418_1_249 (ec24948_4418_1_688 g) ec24948_4418_1_325 (@ec24948_4418_1_184 (ec24948_4418_1_504 ec24948_4418_1_249) (nat_lit 0) (@ec24948_4418_1_474 ec24948_4418_1_329 ec24948_4418_1_249 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec24948_4418_1_413 ec24948_4418_1_585 (ec24948_4418_1_170 (Int.negOfNat (nat_lit 2))) ec24948_4418_1_59))) (@ec24948_4418_1_2 (ec24948_4418_1_1176 g) ec24948_4418_1_323 (ec24948_4418_1_1173 g) ec24948_4418_1_323 ec24948_4418_1_323 (@ec24948_4418_1_45 ec24948_4418_1_856 ec24948_4418_1_834 (ec24948_4418_1_688 g) ec24948_4418_1_325 (ec24948_4418_1_493 ec24948_4418_1_158 ec24948_4418_1_325 ec24948_4418_1_1204)) ec24948_4418_1_389)))))) (@le_refl.{0} Real ec24948_4418_1_29 ec24948_4418_1_323) (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec24948_4418_1_409 (@ec24948_4418_1_147 ec24948_4418_1_409 (nat_lit 0) (@Nat.cast_zero.{0} Real ec24948_4418_1_102))))))

theorem ec24948_4418_1_1897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool) {A : Real}, @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → ∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real Real.instLE (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (Real.exp (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@Nat.cast.{0} Real Real.instNatCast T)) (ec24948_4418_1_786 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.row_bound g T hT z (ec24948_4418_1_786 g) (@ec24948_4418_1_280 (ec24948_4418_1_786 g) (@lt_add_of_lt_of_pos.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec24948_4418_1_29 _ ec24948_4418_1_121 ec24948_4418_1_114 (ec24948_4418_1_672 g) (ec24948_4418_1_977 g) (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec24948_4418_1_121 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec24948_4418_1_473 (@Eq.refl.{1} Bool (Nat.ble ec24948_4418_1_109 (nat_lit 1)))))) (ec24948_4418_1_1895 g z hz)

theorem ec24948_4418_1_1898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool) {A : Real}, @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → ∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real Real.instLE (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (Real.exp (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@Nat.cast.{0} Real Real.instNatCast T)) (ec24948_4418_1_786 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (a : Bool) ↦ @ec24948_4418_1_1897 g T hT z hz a

theorem ec24948_4418_1_1899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → ∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real Real.instLE (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (Real.exp (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@Nat.cast.{0} Real Real.instNatCast T)) (ec24948_4418_1_786 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (a : Bool) ↦ @ec24948_4418_1_1898 g T hT z hz a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

theorem ec24948_4418_1_1900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real Real.instLE (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (Real.exp (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@Nat.cast.{0} Real Real.instNatCast T)) (ec24948_4418_1_786 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (a : Bool) ↦ ec24948_4418_1_1899 g T hT z hz a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.q_deg g a)

@[reducible] noncomputable def ec24948_5651_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_284

@[reducible] noncomputable def ec24948_5651_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_298

@[reducible] noncomputable def ec24948_5651_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_315

@[reducible] noncomputable def ec24948_5651_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_351

@[reducible] noncomputable def ec24948_5651_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_380

@[reducible] noncomputable def ec24948_5651_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_389

@[reducible] noncomputable def ec24948_5651_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_411

@[reducible] noncomputable def ec24948_5651_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_421

@[reducible] noncomputable def ec24948_5651_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_437

@[reducible] noncomputable def ec24948_5651_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_445

@[reducible] noncomputable def ec24948_5651_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_453

@[reducible] noncomputable def ec24948_5651_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_463

@[reducible] noncomputable def ec24948_5651_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_476

@[reducible] noncomputable def ec24948_5651_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_489

@[reducible] noncomputable def ec24948_5651_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_496

@[reducible] noncomputable def ec24948_5651_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_507

@[reducible] noncomputable def ec24948_5651_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_522

@[reducible] noncomputable def ec24948_5651_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_529

@[reducible] noncomputable def ec24948_5651_1_545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_538

@[reducible] noncomputable def ec24948_5651_1_555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_545

@[reducible] noncomputable def ec24948_5651_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_555

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

@[reducible] noncomputable def ec4053_686_1_459 :
    Nat :=
  Nat.add ec4053_686_1_333 ec4053_686_1_336

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


