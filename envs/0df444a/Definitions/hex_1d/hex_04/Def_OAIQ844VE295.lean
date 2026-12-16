-- Prove2me | Definitions.hex_1d.hex_04.Def_OAIQ844VE295
-- name    : OAIQ844VE295
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:12:34.586274+00:00
-- url     : https://prove2.me/theorems/1d04e425-a64b-53ec-94cb-7c4fd6c4e800
-- title:
--   Definitions bundle OAIQ844VE295 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 95 declarations of OpenAI's Lean: 39 definitions and 56 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1452`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1453`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1454`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1455`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1458`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1459`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1462`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1469`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1470`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1471`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1474`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1475`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1478`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1480`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1482`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1483`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1487`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1490`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1491`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1494`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1497`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1499`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1501`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1502`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1503`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1507`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1508`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1509`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE276`, `OAIQ844VE277`, `OAIQ844VE280` and `OAIQ844VE282` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE305`, `OAIQ844VE306`, `OAIQ844VE307` and `OAIQ844VE309`.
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
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9d.hex_b4.Def_OAIQ844VE276
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_38.hex_e9.Def_OAIQ844VE280
import Definitions.hex_89.hex_d4.Def_OAIQ844VE282

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_7006_1_2225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 (Nat.add ec27162_7006_1_950 ec27162_7006_1_1471) (Bool.or Bool.true Bool.true) :=
  ec27162_7006_1_1223 ec27162_7006_1_950 ec27162_7006_1_1471 Bool.true Bool.true (ec27162_7006_1_1233 ec27162_7006_1_912 Bool.true (nat_lit 511) (ec27162_7006_1_1224 ec27162_7006_1_154 ec27162_7006_1_260 ec27162_7006_1_691 ec27162_7006_1_574 (ec27162_7006_1_1230 ec27162_7006_1_89 ec27162_7006_1_651 (nat_lit 10) (ec27162_7006_1_1196 ec27162_7006_1_229 ec27162_7006_1_89 ec27162_7006_1_891 ec27162_7006_1_1210)) (ec27162_7006_1_1386 (nat_lit 7) ec27162_7006_1_1934) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 (Nat.add ec27162_7006_1_808 ec27162_7006_1_839) ec27162_7006_1_154 ec27162_7006_1_260 (Nat.mul (nat_lit 10) ec27162_7006_1_550) (Nat.mul (nat_lit 7) ec27162_7006_1_363) (ec27162_7006_1_1275 ec27162_7006_1_89 ec27162_7006_1_550 (nat_lit 10) (ec27162_7006_1_1240 ec27162_7006_1_105 ec27162_7006_1_89 ec27162_7006_1_963 ec27162_7006_1_1257)) (ec27162_7006_1_1283 ec27162_7006_1_157 ec27162_7006_1_363 (nat_lit 7) (ec27162_7006_1_1246 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec27162_7006_1_1866)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1247 ec27162_7006_1_808 ec27162_7006_1_839 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1247 ec27162_7006_1_774 ec27162_7006_1_260 ec27162_7006_1_562 ec27162_7006_1_446 (ec27162_7006_1_1283 ec27162_7006_1_740 ec27162_7006_1_423 (nat_lit 10) (ec27162_7006_1_1246 ec27162_7006_1_62 ec27162_7006_1_740 ec27162_7006_1_441 ec27162_7006_1_1731)) (ec27162_7006_1_1275 ec27162_7006_1_157 ec27162_7006_1_366 (nat_lit 7) (ec27162_7006_1_1240 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec27162_7006_1_1866)) ec27162_7006_1_2120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1247 ec27162_7006_1_810 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec27162_7006_1_1247 ec27162_7006_1_89 ec27162_7006_1_740 ec27162_7006_1_567 ec27162_7006_1_445 (ec27162_7006_1_1246 ec27162_7006_1_105 ec27162_7006_1_89 ec27162_7006_1_963 ec27162_7006_1_1257) (ec27162_7006_1_1240 ec27162_7006_1_62 ec27162_7006_1_740 ec27162_7006_1_441 ec27162_7006_1_1731) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec27162_7006_1_1223 ec27162_7006_1_927 ec27162_7006_1_1171 Bool.true Bool.false (ec27162_7006_1_1233 ec27162_7006_1_878 Bool.true (nat_lit 9) (ec27162_7006_1_1224 ec27162_7006_1_181 ec27162_7006_1_290 ec27162_7006_1_654 ec27162_7006_1_559 (ec27162_7006_1_1230 ec27162_7006_1_97 ec27162_7006_1_605 (nat_lit 512) (ec27162_7006_1_1196 ec27162_7006_1_113 ec27162_7006_1_97 ec27162_7006_1_724 ec27162_7006_1_1718)) (ec27162_7006_1_1386 (nat_lit 833) ec27162_7006_1_1934) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 (Nat.add ec27162_7006_1_872 ec27162_7006_1_902) ec27162_7006_1_181 ec27162_7006_1_290 (Nat.mul (nat_lit 512) ec27162_7006_1_413) (Nat.mul (nat_lit 833) ec27162_7006_1_367) (ec27162_7006_1_1279 ec27162_7006_1_97 ec27162_7006_1_413 (nat_lit 512) (ec27162_7006_1_1258 ec27162_7006_1_42 ec27162_7006_1_97 ec27162_7006_1_447 ec27162_7006_1_1729)) (ec27162_7006_1_1285 ec27162_7006_1_157 ec27162_7006_1_367 (nat_lit 833) (ec27162_7006_1_1272 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec27162_7006_1_1842)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1256 ec27162_7006_1_872 ec27162_7006_1_902 Bool.true Bool.false (ec27162_7006_1_1282 ec27162_7006_1_821 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1256 ec27162_7006_1_774 ec27162_7006_1_260 ec27162_7006_1_601 ec27162_7006_1_473 (ec27162_7006_1_1285 ec27162_7006_1_740 ec27162_7006_1_537 (nat_lit 10) (ec27162_7006_1_1272 ec27162_7006_1_112 ec27162_7006_1_740 ec27162_7006_1_722 ec27162_7006_1_1236)) (ec27162_7006_1_1279 ec27162_7006_1_157 ec27162_7006_1_375 (nat_lit 7) (ec27162_7006_1_1258 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec27162_7006_1_1842)) ec27162_7006_1_2120)) (ec27162_7006_1_1282 ec27162_7006_1_849 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_7006_1_1256 ec27162_7006_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec27162_7006_1_740) ec27162_7006_1_549 ec27162_7006_1_639 (ec27162_7006_1_1285 ec27162_7006_1_97 ec27162_7006_1_418 (nat_lit 256) (ec27162_7006_1_1272 ec27162_7006_1_42 ec27162_7006_1_97 ec27162_7006_1_447 ec27162_7006_1_1729)) (ec27162_7006_1_1279 ec27162_7006_1_740 ec27162_7006_1_540 (nat_lit 595) (ec27162_7006_1_1258 ec27162_7006_1_112 ec27162_7006_1_740 ec27162_7006_1_722 ec27162_7006_1_1236)) ec27162_7006_1_502.2)))))) (ec27162_7006_1_1233 ec27162_7006_1_1141 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec27162_7006_1_1214 ec27162_7006_1_86 ec27162_7006_1_480 ec27162_7006_1_536 ec27162_7006_1_944 (ec27162_7006_1_1196 ec27162_7006_1_52 ec27162_7006_1_86 ec27162_7006_1_421 ec27162_7006_1_1844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec27162_7006_1_1214 ec27162_7006_1_171 ec27162_7006_1_97 ec27162_7006_1_705 ec27162_7006_1_624 (ec27162_7006_1_1234 ec27162_7006_1_89 ec27162_7006_1_650 (nat_lit 1) (ec27162_7006_1_1207 ec27162_7006_1_229 ec27162_7006_1_89 ec27162_7006_1_891 ec27162_7006_1_1210)) (ec27162_7006_1_1207 ec27162_7006_1_113 ec27162_7006_1_97 ec27162_7006_1_724 ec27162_7006_1_1718)) ec27162_7006_1_503)))

omit g in
theorem ec27162_7006_1_2227 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_7006_1_1599) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1599 Bool.false (nat_lit 6399) (ec27162_7006_1_2004 A D κ H c B K S (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) ec27162_7006_1_1169 ec27162_7006_1_1319 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_709 (ec27162_7006_1_151 H) (ec27162_7006_1_1936 A D κ H c B K S) (ec27162_7006_1_2194 A D κ H c B K S)) (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_867 (ec27162_7006_1_56 H) (ec27162_7006_1_1975 A D κ H c B K S) (ec27162_7006_1_1999 A D κ H c B K S)) (ec27162_7006_1_75 H))

omit g in
theorem ec27162_7006_1_2247 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1609 ec27162_7006_1_1494) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1609 ec27162_7006_1_1494 Bool.false Bool.false (ec27162_7006_1_2227 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2248 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 ec27162_7006_1_334) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_334 ec27162_7006_1_77 ec27162_7006_1_1317 (ec27162_7006_1_2230 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2253 :
    @LT.lt.{0} Real Real.instLT ec27162_7006_1_160 ec27162_7006_1_258 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 (Nat.add ec27162_7006_1_950 ec27162_7006_1_1471) ec27162_7006_1_160 ec27162_7006_1_258 (Nat.mul (nat_lit 2560) ec27162_7006_1_546) (Nat.mul (nat_lit 5957) ec27162_7006_1_410) (ec27162_7006_1_1234 ec27162_7006_1_86 ec27162_7006_1_546 (nat_lit 2560) (ec27162_7006_1_1207 ec27162_7006_1_52 ec27162_7006_1_86 ec27162_7006_1_421 ec27162_7006_1_1844)) (ec27162_7006_1_1230 ec27162_7006_1_157 ec27162_7006_1_410 (nat_lit 5957) (ec27162_7006_1_1196 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec27162_7006_1_1903)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) ec27162_7006_1_2225

omit g in
theorem ec27162_7006_1_2273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1015 (Nat.add ec27162_7006_1_541 ec27162_7006_1_493) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1015 ec27162_7006_1_160 ec27162_7006_1_258 ec27162_7006_1_541 ec27162_7006_1_493 (ec27162_7006_1_1040 ec27162_7006_1_86 ec27162_7006_1_424 (nat_lit 2560) (ec27162_7006_1_1007 ec27162_7006_1_10 ec27162_7006_1_86 ec27162_7006_1_467 ec27162_7006_1_1578)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1015 ec27162_7006_1_157 ec27162_7006_1_349 (nat_lit 5957) (ec27162_7006_1_1014 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec27162_7006_1_1736)) ec27162_7006_1_2253

omit g in
theorem ec27162_7006_1_2274 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 ec27162_7006_1_222) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_222 ec27162_7006_1_740 ec27162_7006_1_888 (ec27162_7006_1_2250 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1015 ec27162_7006_1_838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1015 (Nat.add ec27162_7006_1_811 ec27162_7006_1_838) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1015 ec27162_7006_1_811 ec27162_7006_1_838 Bool.true Bool.false ec27162_7006_1_2273

omit g in
theorem ec27162_7006_1_2294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1015 (Nat.add ec27162_7006_1_811 ec27162_7006_1_838) (Bool.or Bool.true Bool.false) :=
  ec27162_7006_1_2282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1015 ec27162_7006_1_799 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1015 ec27162_7006_1_148 ec27162_7006_1_85 ec27162_7006_1_435 ec27162_7006_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec27162_7006_1_1015 ec27162_7006_1_86 ec27162_7006_1_435 (ec27162_7006_1_1014 ec27162_7006_1_10 ec27162_7006_1_86 ec27162_7006_1_467 ec27162_7006_1_1578)) (ec27162_7006_1_1014 ec27162_7006_1_110 ec27162_7006_1_85 ec27162_7006_1_725 ec27162_7006_1_1013) ec27162_7006_1_39))

omit g in
theorem ec27162_7006_1_2296 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) ec27162_7006_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 ec27162_7006_1_129) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_129 ec27162_7006_1_97 ec27162_7006_1_721 (ec27162_7006_1_2275 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2298 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_129 ec27162_7006_1_721 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_129 ec27162_7006_1_97 ec27162_7006_1_721 (ec27162_7006_1_2275 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2300 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_740)) (Nat.mul (nat_lit 594) ec27162_7006_1_985) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2008 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_985 (nat_lit 594) (ec27162_7006_1_2274 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2302 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_7006_1_740) (Nat.mul (nat_lit 100) ec27162_7006_1_991) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2046 A D κ H c B K S (nat_lit 100) (ec27162_7006_1_2276 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2303 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_89 ec27162_7006_1_1186 → @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_985 ec27162_7006_1_1186) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2011 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_89 ec27162_7006_1_985 ec27162_7006_1_1186 (ec27162_7006_1_2274 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2316 :
    @LT.lt.{0} Real Real.instLT ec27162_7006_1_309 ec27162_7006_1_161 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 (Nat.add ec27162_7006_1_811 ec27162_7006_1_838) ec27162_7006_1_309 ec27162_7006_1_161 (Nat.mul (nat_lit 5957) ec27162_7006_1_380) (Nat.mul (nat_lit 2560) ec27162_7006_1_534) (ec27162_7006_1_1040 ec27162_7006_1_157 ec27162_7006_1_380 (nat_lit 5957) (ec27162_7006_1_1007 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec27162_7006_1_1736)) (ec27162_7006_1_1040 ec27162_7006_1_85 ec27162_7006_1_534 (nat_lit 2560) (ec27162_7006_1_1007 ec27162_7006_1_110 ec27162_7006_1_85 ec27162_7006_1_725 ec27162_7006_1_1013)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_7006_1_2294

omit g in
theorem ec27162_7006_1_2317 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_21 ec27162_7006_1_436 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_21 ec27162_7006_1_96 ec27162_7006_1_436 (ec27162_7006_1_2298 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2318 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 ec27162_7006_1_21) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_21 ec27162_7006_1_96 ec27162_7006_1_436 (ec27162_7006_1_2298 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2319 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) ec27162_7006_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 ec27162_7006_1_21) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_21 ec27162_7006_1_96 ec27162_7006_1_436 (ec27162_7006_1_2298 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2321 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_97) (Nat.mul (nat_lit 256) ec27162_7006_1_959) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2010 A D κ H c B K S ec27162_7006_1_97 ec27162_7006_1_959 (nat_lit 256) (ec27162_7006_1_2296 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2326 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_180 ec27162_7006_1_987 → @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1022 ec27162_7006_1_987) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2006 A D κ H c B K S ec27162_7006_1_773 ec27162_7006_1_180 ec27162_7006_1_1022 ec27162_7006_1_987 (ec27162_7006_1_2300 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2333 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 653636)) (ec27162_7006_1_2317 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2334 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 653636)) (ec27162_7006_1_2317 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2352 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_7006_1_157)) (Nat.mul (nat_lit 69) ec27162_7006_1_926) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2008 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_926 (nat_lit 69) (ec27162_7006_1_2334 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2354 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_558 ec27162_7006_1_718) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_1515 B K ec27162_7006_1_309 ec27162_7006_1_161 ec27162_7006_1_558 ec27162_7006_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_7006_1_1509 B K) ec27162_7006_1_258 ec27162_7006_1_558 (ec27162_7006_1_1614 B K (nat_lit 5957) (ec27162_7006_1_2049 B K))) (ec27162_7006_1_1512 B K ec27162_7006_1_85 ec27162_7006_1_653 (nat_lit 2560) (ec27162_7006_1_1507 B K ec27162_7006_1_204 ec27162_7006_1_85 (ec27162_7006_1_1408 B K) (ec27162_7006_1_1510 B K))) ec27162_7006_1_2316

omit g in
theorem ec27162_7006_1_2359 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.mul (Nat.succ (nat_lit 255)) ec27162_7006_1_920) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_1513 B K ec27162_7006_1_920 Bool.true (nat_lit 255) (ec27162_7006_1_2354 B K)

omit g in
theorem ec27162_7006_1_2365 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) ec27162_7006_1_1144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_953 ec27162_7006_1_1144) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_1518 B K ec27162_7006_1_953 ec27162_7006_1_1144 Bool.true Bool.false (ec27162_7006_1_2359 B K)

omit g in
theorem ec27162_7006_1_2376 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_924) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2009 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_924 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_2000 A D κ H c B K S)) (ec27162_7006_1_2333 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2377 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_924) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2376 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_7006_1_2379 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_762 ec27162_7006_1_1039 → @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_942 ec27162_7006_1_1039) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2009 A D κ H c B K S ec27162_7006_1_270 ec27162_7006_1_762 ec27162_7006_1_942 ec27162_7006_1_1039 (ec27162_7006_1_2352 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2392 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 24908)) ec27162_7006_1_933) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_933 Bool.true (nat_lit 24908) (ec27162_7006_1_2377 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2410 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1447 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_977 ec27162_7006_1_1447) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_977 ec27162_7006_1_1447 Bool.true Bool.true (ec27162_7006_1_2392 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2414 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_96) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1288 ec27162_7006_1_938) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2004 A D κ H c B K S ec27162_7006_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_96) ec27162_7006_1_1288 ec27162_7006_1_938 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_827 ec27162_7006_1_94 (ec27162_7006_1_1963 A D κ H c B K S) (ec27162_7006_1_2148 A D κ H c B K S)) (ec27162_7006_1_2318 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2415 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1288 ec27162_7006_1_938) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2414 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 100))

omit g in
theorem ec27162_7006_1_2432 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1395 B) (Nat.add ec27162_7006_1_833 ec27162_7006_1_840) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2378 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1395 B) ec27162_7006_1_801 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1395 B) ec27162_7006_1_980 (ec27162_7006_1_54 B) ec27162_7006_1_543 ec27162_7006_1_495 (ec27162_7006_1_1389 B ec27162_7006_1_146 ec27162_7006_1_980 (ec27162_7006_1_704 B) (ec27162_7006_1_1388 B)) (ec27162_7006_1_1392 B ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1814 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27162_7006_1_951 B (ec27162_7006_1_582 A D κ H c B K g) ec27162_7006_1_2135)))

omit g in
theorem ec27162_7006_1_2435 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_7006_1_1490) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1490 Bool.false (nat_lit 6399) (ec27162_7006_1_2415 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2452 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1506 ec27162_7006_1_1680) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1506 ec27162_7006_1_1680 Bool.false Bool.false (ec27162_7006_1_2435 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2459 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_126 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_341 (ec27162_7006_1_1345 B) ec27162_7006_1_1231 ec27162_7006_1_295 (ec27162_7006_1_126 B) ec27162_7006_1_452 ec27162_7006_1_591 (ec27162_7006_1_1412 B ec27162_7006_1_157 ec27162_7006_1_353 (nat_lit 5865) (ec27162_7006_1_1392 B (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_7006_1_1894 B))) (ec27162_7006_1_1407 B (ec27162_7006_1_54 B) ec27162_7006_1_412 (nat_lit 256) (ec27162_7006_1_1389 B ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1814 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2432 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2472 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_985 ec27162_7006_1_1186) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2303 A D κ H c B K S (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_733 ec27162_7006_1_89 (ec27162_7006_1_1942 A D κ H c B K S) (ec27162_7006_1_2187 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2473 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_985 ec27162_7006_1_1186) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2472 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_7006_1_2479 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.add ec27162_7006_1_564 ec27162_7006_1_659) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1303 B K) ec27162_7006_1_295 (ec27162_7006_1_126 B) ec27162_7006_1_564 ec27162_7006_1_659 (ec27162_7006_1_1316 B K ec27162_7006_1_157 ec27162_7006_1_464 (nat_lit 5865) (ec27162_7006_1_1306 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_7006_1_1927 B K))) (ec27162_7006_1_1318 B K (ec27162_7006_1_54 B) ec27162_7006_1_626 (nat_lit 256) (ec27162_7006_1_1305 B K ec27162_7006_1_121 (ec27162_7006_1_54 B) (ec27162_7006_1_830 B K) (ec27162_7006_1_1738 B K))) (ec27162_7006_1_2459 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2480 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) ec27162_7006_1_1145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.add ec27162_7006_1_880 ec27162_7006_1_1145) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1309 B K ec27162_7006_1_880 ec27162_7006_1_1145 Bool.true Bool.false (ec27162_7006_1_2479 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2481 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1486) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1486 Bool.false (nat_lit 12799) (ec27162_7006_1_2473 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2592 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1022 ec27162_7006_1_987) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2326 A D κ H c B K S (ec27162_7006_1_2321 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2593 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1022 ec27162_7006_1_987) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2592 A D κ H c B K S ec27162_7006_1_518

omit g in
theorem ec27162_7006_1_2609 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_7006_1_1451) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1451 Bool.false (nat_lit 49) (ec27162_7006_1_2593 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2612 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_942 ec27162_7006_1_1039) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2379 A D κ H c B K S (ec27162_7006_1_2302 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2613 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_942 ec27162_7006_1_1039) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2612 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g in
theorem ec27162_7006_1_2623 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1622 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1463 ec27162_7006_1_1622) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1463 ec27162_7006_1_1622 Bool.false Bool.true (ec27162_7006_1_2609 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2631 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 360)) ec27162_7006_1_1432) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1432 Bool.true (nat_lit 360) (ec27162_7006_1_2613 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2657 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1609 ec27162_7006_1_1494) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2247 A D κ H c B K S (ec27162_7006_1_2481 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2661 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1818 ec27162_7006_1_1839) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1818 ec27162_7006_1_1839 Bool.false Bool.false (ec27162_7006_1_2657 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2730 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_977 ec27162_7006_1_1447) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2410 A D κ H c B K S (ec27162_7006_1_2631 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2819 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1463 ec27162_7006_1_1622) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2623 A D κ H c B K S (ec27162_7006_1_2730 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2821 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1807 ec27162_7006_1_1949) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1807 ec27162_7006_1_1949 Bool.true Bool.false (ec27162_7006_1_2819 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2948 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_237 (ec27162_7006_1_1461 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_2136 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_1452 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1324 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1453 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1326 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1454 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1325 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1455 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1323 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1458 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1353 g p

@[reducible] noncomputable def ec73979_3284_1_1459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1345 g T

@[reducible] noncomputable def ec73979_3284_1_1460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1342 g p

@[reducible] noncomputable def ec73979_3284_1_1461 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1340 g p

@[reducible] noncomputable def ec73979_3284_1_1462 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1372 g p

@[reducible] noncomputable def ec73979_3284_1_1464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1358 g p

@[reducible] noncomputable def ec73979_3284_1_1469 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1349 g p

@[reducible] noncomputable def ec73979_3284_1_1470 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1343 g p

@[reducible] noncomputable def ec73979_3284_1_1471 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1339 g p

theorem ec73979_3284_1_1472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1352 g p

@[reducible] noncomputable def ec73979_3284_1_1474 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1356 g p

@[reducible] noncomputable def ec73979_3284_1_1475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1360 g p

@[reducible] noncomputable def ec73979_3284_1_1477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1351 g p

@[reducible] noncomputable def ec73979_3284_1_1478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1359 g p

@[reducible] noncomputable def ec73979_3284_1_1480 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1369 g T

@[reducible] noncomputable def ec73979_3284_1_1482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1347 g p

@[reducible] noncomputable def ec73979_3284_1_1483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1355 g p

@[reducible] noncomputable def ec73979_3284_1_1484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1348 g p

@[reducible] noncomputable def ec73979_3284_1_1486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1367 g p

@[reducible] noncomputable def ec73979_3284_1_1487 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1336 g p

@[reducible] noncomputable def ec73979_3284_1_1490 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1338 g p

@[reducible] noncomputable def ec73979_3284_1_1491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1328 g T

@[reducible] noncomputable def ec73979_3284_1_1492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1344 g p

@[reducible] noncomputable def ec73979_3284_1_1493 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1330 g p

@[reducible] noncomputable def ec73979_3284_1_1494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_1331 g p

@[reducible] noncomputable def ec73979_3284_1_1497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1373 g p

@[reducible] noncomputable def ec73979_3284_1_1498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1364 g p

@[reducible] noncomputable def ec73979_3284_1_1499 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1327 g p

@[reducible] noncomputable def ec73979_3284_1_1501 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1335 g p

@[reducible] noncomputable def ec73979_3284_1_1502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1363 g p

@[reducible] noncomputable def ec73979_3284_1_1503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1371 g p

@[reducible] noncomputable def ec73979_3284_1_1504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1368 g p

@[reducible] noncomputable def ec73979_3284_1_1505 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1354 g p

@[reducible] noncomputable def ec73979_3284_1_1507 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1417 g p hp

@[reducible] noncomputable def ec73979_3284_1_1508 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1405 g T p

@[reducible] noncomputable def ec73979_3284_1_1509 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1385 g T p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


