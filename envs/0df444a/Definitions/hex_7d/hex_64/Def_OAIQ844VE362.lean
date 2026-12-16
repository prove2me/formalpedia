-- Prove2me | Definitions.hex_7d.hex_64.Def_OAIQ844VE362
-- name    : OAIQ844VE362
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:05:15.932929+00:00
-- url     : https://prove2.me/theorems/7d6437df-b11e-5557-b09a-bb553697b419
-- title:
--   Definitions bundle OAIQ844VE362 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 206 declarations of OpenAI's Lean: 119 definitions and 87 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1086`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1090`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_305`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_517`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_518`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_520`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_524`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_528`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_531`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_540`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_558`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_559`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_580`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_592`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_593`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_608`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_611`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_615`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_618`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_625` and 79 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE347`, `OAIQ844VE349` and `OAIQ844VE350` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE370`, `OAIQ844VE371` and `OAIQ844VE372`.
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
import Definitions.hex_7a.hex_60.Def_OAIQ844VE350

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
theorem ec27162_8072_1_3235 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_1343 B) ec27162_8072_1_1919 → @LE.le.{0} Real Real.instLE c (ec27162_8072_1_1343 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1869 ec27162_8072_1_1919) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2926 A D κ H c B S c (ec27162_8072_1_1343 B) ec27162_8072_1_1869 ec27162_8072_1_1919 (ec27162_8072_1_3221 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3243 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) B ec27162_8072_1_1781 → @LE.le.{0} Real Real.instLE ec27162_8072_1_1493 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1820 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2926 A D κ H c B S ec27162_8072_1_1493 B ec27162_8072_1_1820 ec27162_8072_1_1781 (ec27162_8072_1_3236 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3265 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_8072_1_1179)) (Nat.mul (nat_lit 100) ec27162_8072_1_1710) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2924 A D κ H c B S ec27162_8072_1_1179 ec27162_8072_1_1710 (nat_lit 100) (ec27162_8072_1_3255 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3271 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_427 ec27162_8072_1_1713 → @LT.lt.{0} Real Real.instLT ec27162_8072_1_1206 ec27162_8072_1_427 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1746 ec27162_8072_1_1713) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2929 A D κ H c B S ec27162_8072_1_1206 ec27162_8072_1_427 ec27162_8072_1_1746 ec27162_8072_1_1713 (ec27162_8072_1_3265 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3310 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE c (ec27162_8072_1_1343 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1869 ec27162_8072_1_1919) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3235 A D κ H c B S (ec27162_8072_1_3209 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3311 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1869 ec27162_8072_1_1919) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3310 A D κ H c B S (ec27162_8072_1_483 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3314 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1228799)) ec27162_8072_1_2434) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2434 Bool.false (nat_lit 1228799) (ec27162_8072_1_3311 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3324 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_8072_1_1493 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1820 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3243 A D κ H c B S (ec27162_8072_1_3239 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3325 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1820 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3324 A D κ H c B S (ec27162_8072_1_923 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3327 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530624436)) ec27162_8072_1_2382) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2382 Bool.false (nat_lit 80530624436) (ec27162_8072_1_3325 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3331 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2392 ec27162_8072_1_2444) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2392 ec27162_8072_1_2444 Bool.false Bool.false (ec27162_8072_1_3327 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3341 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_8072_1_1206 ec27162_8072_1_427 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1746 ec27162_8072_1_1713) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3271 A D κ H c B S (ec27162_8072_1_3270 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3342 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1746 ec27162_8072_1_1713) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3341 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_8072_1_3343 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 16383)) ec27162_8072_1_2328) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2328 Bool.true (nat_lit 16383) (ec27162_8072_1_3342 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3346 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2339 ec27162_8072_1_2686) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2339 ec27162_8072_1_2686 Bool.true Bool.false (ec27162_8072_1_3343 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3385 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2392 ec27162_8072_1_2444) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3331 A D κ H c B K S g (ec27162_8072_1_3314 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3393 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2339 ec27162_8072_1_2686) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3346 A D κ H c B S (ec27162_8072_1_3385 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_4256 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)

omit g in
theorem ec27162_8072_1_4258 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)

omit g in
theorem ec27162_8072_1_4259 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_4254 B T)

omit g in
theorem ec27162_8072_1_4260 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_4254 B T)

omit g in
theorem ec27162_8072_1_4273 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)

omit g in
theorem ec27162_8072_1_4275 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)

omit g in
theorem ec27162_8072_1_4276 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.true :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4277 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4278 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4279 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4280 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4281 :
    ∀ (H c B T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4282 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4284 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4286 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4420 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_4259 B T

omit g in
theorem ec27162_8072_1_4486 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_4260 B T

omit g in
theorem ec27162_8072_1_4578 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4282 H c B T

omit g in
theorem ec27162_8072_1_4580 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4286 H c B T

omit g in
theorem ec27162_8072_1_4589 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4280 H c B T

omit g in
theorem ec27162_8072_1_4590 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4278 H c B T

omit g in
theorem ec27162_8072_1_4601 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4279 H c B T

omit g in
theorem ec27162_8072_1_4613 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4277 H c B T

omit g in
theorem ec27162_8072_1_4747 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_4486 B T

omit g in
theorem ec27162_8072_1_4826 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_4420 B T

omit g in
theorem ec27162_8072_1_4882 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4601 H c B T

omit g in
theorem ec27162_8072_1_4888 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4590 H c B T

omit g in
theorem ec27162_8072_1_4894 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4580 H c B T

omit g in
theorem ec27162_8072_1_4909 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4613 H c B T

omit g in
theorem ec27162_8072_1_4912 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4589 H c B T

omit g in
theorem ec27162_8072_1_4916 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4578 H c B T

omit g in
theorem ec27162_8072_1_5032 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_4826 B T

omit g in
theorem ec27162_8072_1_5159 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_4747 B T

omit g in
theorem ec27162_8072_1_5188 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4888 H c B T

omit g in
theorem ec27162_8072_1_5192 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4916 H c B T

omit g in
theorem ec27162_8072_1_5207 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4882 H c B T

omit g in
theorem ec27162_8072_1_5217 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4912 H c B T

omit g in
theorem ec27162_8072_1_5223 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4909 H c B T

omit g in
theorem ec27162_8072_1_5235 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4894 H c B T

omit g in
theorem ec27162_8072_1_5304 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_5159 B T

omit g in
theorem ec27162_8072_1_5388 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_5032 B T

omit g in
theorem ec27162_8072_1_5499 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5217 H c B T

omit g in
theorem ec27162_8072_1_5502 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5192 H c B T

omit g in
theorem ec27162_8072_1_5504 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5223 H c B T

omit g in
theorem ec27162_8072_1_5510 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5207 H c B T

omit g in
theorem ec27162_8072_1_5516 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5235 H c B T

omit g in
theorem ec27162_8072_1_5538 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5188 H c B T

omit g in
theorem ec27162_8072_1_5675 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_5388 B T

omit g in
theorem ec27162_8072_1_5710 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_5304 B T

omit g in
theorem ec27162_8072_1_5813 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5516 H c B T

omit g in
theorem ec27162_8072_1_5818 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5510 H c B T

omit g in
theorem ec27162_8072_1_5822 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5538 H c B T

omit g in
theorem ec27162_8072_1_5829 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5504 H c B T

omit g in
theorem ec27162_8072_1_5836 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5499 H c B T

omit g in
theorem ec27162_8072_1_5844 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5502 H c B T

omit g in
theorem ec27162_8072_1_5926 :
    ∀ (B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4254 B T) (Nat.add k l) (Bool.or s t) :=
  fun (B T : Real) ↦ ec27162_8072_1_5675 B T

omit g in
theorem ec27162_8072_1_5935 :
    ∀ (B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4254 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B T : Real) ↦ ec27162_8072_1_5710 B T

omit g in
theorem ec27162_8072_1_5939 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5844 H c B T

omit g in
theorem ec27162_8072_1_5941 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5818 H c B T

omit g in
theorem ec27162_8072_1_5943 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5822 H c B T

omit g in
theorem ec27162_8072_1_5946 :
    ∀ (H c B T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5829 H c B T

omit g in
theorem ec27162_8072_1_5951 :
    ∀ (H c B T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) (Bool.or s t) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5813 H c B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec24948_5651_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_268

@[reducible] noncomputable def ec24948_5651_1_305 :
    Nat :=
  ec24948_5651_1_289 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_348 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_92

@[reducible] noncomputable def ec24948_5651_1_517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508

@[reducible] noncomputable def ec24948_5651_1_518 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508

@[reducible] noncomputable def ec24948_5651_1_520 :
    Nat :=
  ec24948_5651_1_517 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_524 :
    Nat :=
  ec24948_5651_1_518 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_528 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_17

@[reducible] noncomputable def ec24948_5651_1_530 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_524

@[reducible] noncomputable def ec24948_5651_1_531 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_17

@[reducible] noncomputable def ec24948_5651_1_536 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_105

@[reducible] noncomputable def ec24948_5651_1_537 :
    Nat :=
  Nat.mul (nat_lit 594) ec24948_5651_1_528

@[reducible] noncomputable def ec24948_5651_1_540 :
    Nat :=
  ec24948_5651_1_28 ec24948_5651_1_530

@[reducible] noncomputable def ec24948_5651_1_546 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_150

@[reducible] noncomputable def ec24948_5651_1_547 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_150

@[reducible] noncomputable def ec24948_5651_1_558 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_191

@[reducible] noncomputable def ec24948_5651_1_559 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_191

@[reducible] noncomputable def ec24948_5651_1_577 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_224

@[reducible] noncomputable def ec24948_5651_1_580 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_224

@[reducible] noncomputable def ec24948_5651_1_592 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_246

@[reducible] noncomputable def ec24948_5651_1_593 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_246

@[reducible] noncomputable def ec24948_5651_1_608 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_271

@[reducible] noncomputable def ec24948_5651_1_611 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_271

@[reducible] noncomputable def ec24948_5651_1_615 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_296

@[reducible] noncomputable def ec24948_5651_1_618 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_296

@[reducible] noncomputable def ec24948_5651_1_625 :
    Nat → Nat :=
  Nat.add ec24948_5651_1_615

@[reducible] noncomputable def ec24948_5651_1_629 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_331

@[reducible] noncomputable def ec24948_5651_1_635 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_352

@[reducible] noncomputable def ec24948_5651_1_637 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_352

@[reducible] noncomputable def ec24948_5651_1_644 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_379

@[reducible] noncomputable def ec24948_5651_1_646 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_379

@[reducible] noncomputable def ec24948_5651_1_652 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_394

@[reducible] noncomputable def ec24948_5651_1_653 :
    Nat :=
  Nat.mul (nat_lit 4) ec24948_5651_1_646

@[reducible] noncomputable def ec24948_5651_1_657 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_394

@[reducible] noncomputable def ec24948_5651_1_663 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_414

@[reducible] noncomputable def ec24948_5651_1_664 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_414

@[reducible] noncomputable def ec24948_5651_1_674 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_422

@[reducible] noncomputable def ec24948_5651_1_675 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_422

@[reducible] noncomputable def ec24948_5651_1_677 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_435

@[reducible] noncomputable def ec24948_5651_1_679 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_435

@[reducible] noncomputable def ec24948_5651_1_683 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_450

@[reducible] noncomputable def ec24948_5651_1_686 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_450

@[reducible] noncomputable def ec24948_5651_1_695 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_452

@[reducible] noncomputable def ec24948_5651_1_697 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_452

@[reducible] noncomputable def ec24948_5651_1_703 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_470

@[reducible] noncomputable def ec24948_5651_1_710 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_470

@[reducible] noncomputable def ec24948_5651_1_713 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_475

@[reducible] noncomputable def ec24948_5651_1_714 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_475

@[reducible] noncomputable def ec24948_5651_1_720 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_487

@[reducible] noncomputable def ec24948_5651_1_722 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_487

@[reducible] noncomputable def ec24948_5651_1_723 :
    Nat :=
  ec24948_5651_1_517 ec24948_5651_1_498

@[reducible] noncomputable def ec24948_5651_1_724 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5651_1_720

@[reducible] noncomputable def ec24948_5651_1_725 :
    Nat :=
  ec24948_5651_1_518 ec24948_5651_1_498

@[reducible] noncomputable def ec24948_5651_1_728 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_5651_1_722

@[reducible] noncomputable def ec24948_5651_1_731 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5651_1_723

@[reducible] noncomputable def ec24948_5651_1_733 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_725

@[reducible] noncomputable def ec24948_5651_1_752 :
    Nat :=
  Nat.add ec24948_5651_1_520 ec24948_5651_1_531

@[reducible] noncomputable def ec24948_5651_1_765 :
    Nat :=
  ec24948_5651_1_28 ec24948_5651_1_752

@[reducible] noncomputable def ec24948_5651_1_790 :
    Nat :=
  Nat.add ec24948_5651_1_546 ec24948_5651_1_558

@[reducible] noncomputable def ec24948_5651_1_797 :
    Nat :=
  Nat.add ec24948_5651_1_547 ec24948_5651_1_593

@[reducible] noncomputable def ec24948_5651_1_807 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_797

@[reducible] noncomputable def ec24948_5651_1_826 :
    Nat :=
  Nat.add ec24948_5651_1_577 ec24948_5651_1_663

@[reducible] noncomputable def ec24948_5651_1_830 :
    Nat :=
  Nat.add ec24948_5651_1_611 ec24948_5651_1_674

@[reducible] noncomputable def ec24948_5651_1_832 :
    Nat :=
  ec24948_5651_1_625 ec24948_5651_1_664

@[reducible] noncomputable def ec24948_5651_1_837 :
    Nat :=
  ec24948_5651_1_625 ec24948_5651_1_675

@[reducible] noncomputable def ec24948_5651_1_838 :
    Nat :=
  Nat.add ec24948_5651_1_608 ec24948_5651_1_677

@[reducible] noncomputable def ec24948_5651_1_839 :
    Nat :=
  Nat.add ec24948_5651_1_653 ec24948_5651_1_635

@[reducible] noncomputable def ec24948_5651_1_840 :
    Nat :=
  Nat.add ec24948_5651_1_528 ec24948_5651_1_725

@[reducible] noncomputable def ec24948_5651_1_841 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_832

@[reducible] noncomputable def ec24948_5651_1_845 :
    Nat :=
  Nat.add ec24948_5651_1_537 ec24948_5651_1_728

@[reducible] noncomputable def ec24948_5651_1_846 :
    Nat :=
  Nat.add ec24948_5651_1_652 ec24948_5651_1_644

@[reducible] noncomputable def ec24948_5651_1_849 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_839

@[reducible] noncomputable def ec24948_5651_1_850 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec24948_5651_1_840

@[reducible] noncomputable def ec24948_5651_1_856 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_846

@[reducible] noncomputable def ec24948_5651_1_858 :
    Nat :=
  ec24948_5651_1_38 ec24948_5651_1_845

@[reducible] noncomputable def ec24948_5651_1_867 :
    Nat :=
  Nat.add ec24948_5651_1_644 ec24948_5651_1_695

@[reducible] noncomputable def ec24948_5651_1_869 :
    Nat :=
  Nat.add ec24948_5651_1_686 ec24948_5651_1_657

@[reducible] noncomputable def ec24948_5651_1_871 :
    Nat :=
  Nat.add ec24948_5651_1_637 ec24948_5651_1_714

@[reducible] noncomputable def ec24948_5651_1_873 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_869

@[reducible] noncomputable def ec24948_5651_1_879 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_871

@[reducible] noncomputable def ec24948_5651_1_890 :
    Nat :=
  Nat.add ec24948_5651_1_536 ec24948_5651_1_790

@[reducible] noncomputable def ec24948_5651_1_892 :
    Nat :=
  Nat.add ec24948_5651_1_679 ec24948_5651_1_713

@[reducible] noncomputable def ec24948_5651_1_894 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_890

@[reducible] noncomputable def ec24948_5651_1_896 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_892

@[reducible] noncomputable def ec24948_5651_1_913 :
    Nat :=
  Nat.add ec24948_5651_1_697 ec24948_5651_1_733

@[reducible] noncomputable def ec24948_5651_1_914 :
    Nat :=
  Nat.add ec24948_5651_1_724 ec24948_5651_1_710

@[reducible] noncomputable def ec24948_5651_1_915 :
    Nat :=
  Nat.add ec24948_5651_1_731 ec24948_5651_1_703

@[reducible] noncomputable def ec24948_5651_1_918 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_913

@[reducible] noncomputable def ec24948_5651_1_919 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_914

@[reducible] noncomputable def ec24948_5651_1_942 :
    Nat :=
  Nat.add ec24948_5651_1_559 ec24948_5651_1_837

@[reducible] noncomputable def ec24948_5651_1_943 :
    Nat :=
  Nat.add ec24948_5651_1_830 ec24948_5651_1_580

@[reducible] noncomputable def ec24948_5651_1_945 :
    Nat :=
  Nat.add ec24948_5651_1_826 ec24948_5651_1_629

@[reducible] noncomputable def ec24948_5651_1_946 :
    Nat :=
  Nat.add ec24948_5651_1_858 ec24948_5651_1_540

@[reducible] noncomputable def ec24948_5651_1_947 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_943

@[reducible] noncomputable def ec24948_5651_1_948 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_942

@[reducible] noncomputable def ec24948_5651_1_949 :
    Nat :=
  Nat.add ec24948_5651_1_592 ec24948_5651_1_838

@[reducible] noncomputable def ec24948_5651_1_950 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_945

@[reducible] noncomputable def ec24948_5651_1_952 :
    Nat :=
  ec24948_5651_1_68 ec24948_5651_1_949

@[reducible] noncomputable def ec24948_5651_1_961 :
    Nat :=
  Nat.add ec24948_5651_1_618 ec24948_5651_1_867

@[reducible] noncomputable def ec24948_5651_1_963 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_961

@[reducible] noncomputable def ec24948_5651_1_974 :
    Nat :=
  Nat.add ec24948_5651_1_765 ec24948_5651_1_849

@[reducible] noncomputable def ec24948_5651_1_982 :
    Nat :=
  Nat.add ec24948_5651_1_915 ec24948_5651_1_683

@[reducible] noncomputable def ec24948_5651_1_985 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_982

@[reducible] noncomputable def ec24948_5651_1_991 :
    Nat :=
  Nat.add ec24948_5651_1_850 ec24948_5651_1_841

@[reducible] noncomputable def ec24948_5651_1_998 :
    Nat :=
  Nat.add ec24948_5651_1_918 ec24948_5651_1_807

@[reducible] noncomputable def ec24948_5651_1_1023 :
    Nat :=
  Nat.add ec24948_5651_1_856 ec24948_5651_1_963

@[reducible] noncomputable def ec24948_5651_1_1024 :
    Nat :=
  Nat.add ec24948_5651_1_952 ec24948_5651_1_894

@[reducible] noncomputable def ec24948_5651_1_1027 :
    Nat :=
  Nat.add ec24948_5651_1_947 ec24948_5651_1_948

@[reducible] noncomputable def ec24948_5651_1_1028 :
    Nat :=
  Nat.add ec24948_5651_1_879 ec24948_5651_1_974

@[reducible] noncomputable def ec24948_5651_1_1030 :
    Nat :=
  Nat.add ec24948_5651_1_873 ec24948_5651_1_985

@[reducible] noncomputable def ec24948_5651_1_1039 :
    Nat :=
  Nat.add ec24948_5651_1_896 ec24948_5651_1_998

theorem ec24948_5651_1_1066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)

theorem ec24948_5651_1_1070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5651_1_1061 g T)

theorem ec24948_5651_1_1072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1061 g T)

theorem ec24948_5651_1_1074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1061 g T)

theorem ec24948_5651_1_1075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1061 g T)

@[reducible] noncomputable def ec24948_5651_1_1082 :
    Nat :=
  Nat.add ec24948_5651_1_919 ec24948_5651_1_1023

@[reducible] noncomputable def ec24948_5651_1_1086 :
    Nat :=
  Nat.add ec24948_5651_1_950 ec24948_5651_1_1024

@[reducible] noncomputable def ec24948_5651_1_1090 :
    Nat :=
  Nat.add ec24948_5651_1_946 ec24948_5651_1_1028

@[reducible] noncomputable def ec24948_5651_1_1100 :
    Nat :=
  Nat.add ec24948_5651_1_991 ec24948_5651_1_1039

theorem ec24948_5651_1_1109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_433 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_297 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24948_5651_1_433 g T) (ec24948_5651_1_297 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec24948_5651_1_89 T) (ec24948_5651_1_324 g) (ec24948_5651_1_140 g) (ec24948_5651_1_433 g T) (ec24948_5651_1_297 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec24948_5651_1_220 T (ec24948_5651_1_324 g)) (ec24948_5651_1_433 g T) (ec24948_5651_1_495 g T) (ec24948_5651_1_115 T (ec24948_5651_1_324 g) (ec24948_5651_1_301 T) (ec24948_5651_1_443 g) (ec24948_5651_1_495 g T) (ec24948_5651_1_109 T) (ec24948_5651_1_340 g) (ec24948_5651_1_213 T (ec24948_5651_1_443 g) (ec24948_5651_1_443 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24948_5651_1_443 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_324 g) (ec24948_5651_1_89 T) (ec24948_5651_1_443 g) (ec24948_5651_1_301 T) (ec24948_5651_1_495 g T) (ec24948_5651_1_340 g) (ec24948_5651_1_109 T) (ec24948_5651_1_99 T (ec24948_5651_1_443 g) ec24948_5651_1_131 (ec24948_5651_1_443 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec24948_5651_1_443 g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24948_5651_1_297 g T)) (ec24948_5651_1_513 g))

theorem ec24948_5651_1_1120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)

theorem ec24948_5651_1_1122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)

@[reducible] noncomputable def ec24948_5651_1_1133 :
    Nat :=
  Nat.add ec24948_5651_1_1030 ec24948_5651_1_1082

@[reducible] noncomputable def ec24948_5651_1_1134 :
    Nat :=
  Nat.add ec24948_5651_1_1027 ec24948_5651_1_1086

@[reducible] noncomputable def ec24948_5651_1_1143 :
    Nat :=
  Nat.add ec24948_5651_1_1090 ec24948_5651_1_1100

@[reducible] noncomputable def ec24948_5651_1_1176 :
    Nat :=
  Nat.add ec24948_5651_1_1133 ec24948_5651_1_1134

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


