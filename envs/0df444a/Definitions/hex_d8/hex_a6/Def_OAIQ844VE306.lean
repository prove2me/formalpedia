-- Prove2me | Definitions.hex_d8.hex_a6.Def_OAIQ844VE306
-- name    : OAIQ844VE306
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:12.875489+00:00
-- url     : https://prove2.me/theorems/d8a6993c-781e-59e7-b487-6a0e6fe2321d
-- title:
--   Definitions bundle OAIQ844VE306 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 184 declarations of OpenAI's Lean: 135 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_597`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_605`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_609`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_613`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_617`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_621`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_623`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_626`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_630`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_632`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_633`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_638`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_641`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_642`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_647`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_648`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_654`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_659`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_667`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_668`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_669`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_681`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_687`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_688` and 95 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE293`, `OAIQ844VE294`, `OAIQ844VE295` and `OAIQ844VE297` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE323`, `OAIQ844VE327` and `OAIQ844VE328`.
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
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_5f.hex_26.Def_OAIQ844VE294
import Definitions.hex_1d.hex_04.Def_OAIQ844VE295
import Definitions.hex_66.hex_df.Def_OAIQ844VE297

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_7006_1_2332 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_646 B K) ec27162_7006_1_1696 → @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1378 ec27162_7006_1_1696) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) ec27162_7006_1_1378 ec27162_7006_1_1696 (ec27162_7006_1_2290 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2451 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_953 ec27162_7006_1_1144) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2365 B K (ec27162_7006_1_1513 B K ec27162_7006_1_1104 Bool.false (nat_lit 655359) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1509 B K) (ec27162_7006_1_646 B K) (ec27162_7006_1_1017 B K) ec27162_7006_1_893 ec27162_7006_1_636 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_1509 B K) (ec27162_7006_1_497 B K) ec27162_7006_1_85 ec27162_7006_1_578 ec27162_7006_1_666 (ec27162_7006_1_1511 B K ec27162_7006_1_34 (ec27162_7006_1_497 B K) ec27162_7006_1_477 (ec27162_7006_1_1950 B K)) (ec27162_7006_1_1511 B K ec27162_7006_1_204 ec27162_7006_1_85 (ec27162_7006_1_1408 B K) (ec27162_7006_1_1510 B K))) (ec27162_7006_1_1507 B K ec27162_7006_1_133 (ec27162_7006_1_1017 B K) (ec27162_7006_1_819 B K) (ec27162_7006_1_1888 B K)) (ec27162_7006_1_2147 A D κ H c B K g)))

omit g in
theorem ec27162_7006_1_2471 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_185 ec27162_7006_1_77)) (Nat.add ec27162_7006_1_1203 ec27162_7006_1_1033) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_185 ec27162_7006_1_77 ec27162_7006_1_1203 ec27162_7006_1_1033 (ec27162_7006_1_2008 A D κ H c B K S ec27162_7006_1_89 ec27162_7006_1_1182 (nat_lit 2) (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_733 ec27162_7006_1_89 (ec27162_7006_1_1942 A D κ H c B K S) (ec27162_7006_1_2187 A D κ H c B K S))) (ec27162_7006_1_2248 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2484 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_96 ec27162_7006_1_936 → @Eq.{1} Real ec27162_7006_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_185 ec27162_7006_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1503 ec27162_7006_1_936) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2011 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_185 ec27162_7006_1_77) ec27162_7006_1_96 ec27162_7006_1_1503 ec27162_7006_1_936 (ec27162_7006_1_2471 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2485 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_85 ec27162_7006_1_1454 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1327 ec27162_7006_1_1454) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_497 B K) ec27162_7006_1_85 ec27162_7006_1_1327 ec27162_7006_1_1454 (ec27162_7006_1_2454 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2492 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1151 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_618) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_618 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1787 H B K) (ec27162_7006_1_2464 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2508 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_1384 B K) ec27162_7006_1_1626 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1209 ec27162_7006_1_1626) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2101 A D κ H c B K S (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) ec27162_7006_1_1209 ec27162_7006_1_1626 (ec27162_7006_1_2492 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2523 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.add ec27162_7006_1_880 ec27162_7006_1_1145) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2480 A D κ H c B K g (ec27162_7006_1_1320 B K ec27162_7006_1_1111 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1303 B K) (ec27162_7006_1_220 B K) (ec27162_7006_1_497 B K) ec27162_7006_1_919 ec27162_7006_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_1303 B K) (ec27162_7006_1_47 K) (ec27162_7006_1_54 B) ec27162_7006_1_678 ec27162_7006_1_638 (ec27162_7006_1_1306 B K ec27162_7006_1_194 (ec27162_7006_1_47 K) (ec27162_7006_1_966 B K) (ec27162_7006_1_1302 B K)) (ec27162_7006_1_1306 B K ec27162_7006_1_121 (ec27162_7006_1_54 B) (ec27162_7006_1_830 B K) (ec27162_7006_1_1738 B K))) (ec27162_7006_1_1305 B K ec27162_7006_1_22 (ec27162_7006_1_497 B K) ec27162_7006_1_439 (ec27162_7006_1_1873 B K)) (ec27162_7006_1_2144 A D κ H c B K g)))

omit g in
theorem ec27162_7006_1_2531 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1327 ec27162_7006_1_1454) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2485 A D κ H c B K S (ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_995 ec27162_7006_1_85 (ec27162_7006_1_2087 A D κ H c B K S) (ec27162_7006_1_2108 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2532 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.add ec27162_7006_1_757 ec27162_7006_1_1456) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1309 B K ec27162_7006_1_757 ec27162_7006_1_1456 Bool.false Bool.true (ec27162_7006_1_1320 B K ec27162_7006_1_717 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1303 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_47 K) (nat_lit 0) ec27162_7006_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1303 B K)) (ec27162_7006_1_1305 B K ec27162_7006_1_194 (ec27162_7006_1_47 K) (ec27162_7006_1_966 B K) (ec27162_7006_1_1302 B K)) (ec27162_7006_1_1117 A D κ H c B K g))) (ec27162_7006_1_2523 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2547 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_551 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_460 (ec27162_7006_1_1134 B K) (Nat.add ec27162_7006_1_757 ec27162_7006_1_1456) ec27162_7006_1_295 (ec27162_7006_1_551 B K) ec27162_7006_1_557 (Nat.mul (nat_lit 256) ec27162_7006_1_547) (ec27162_7006_1_1318 B K ec27162_7006_1_157 ec27162_7006_1_458 (nat_lit 5865) (ec27162_7006_1_1305 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_7006_1_1927 B K))) (ec27162_7006_1_1316 B K (ec27162_7006_1_497 B K) ec27162_7006_1_547 (nat_lit 256) (ec27162_7006_1_1306 B K ec27162_7006_1_22 (ec27162_7006_1_497 B K) ec27162_7006_1_439 (ec27162_7006_1_1873 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2532 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2573 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_538 ec27162_7006_1_619) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1515 B K ec27162_7006_1_295 (ec27162_7006_1_551 B K) ec27162_7006_1_538 ec27162_7006_1_619 (ec27162_7006_1_1514 B K ec27162_7006_1_157 ec27162_7006_1_482 (nat_lit 5865) (ec27162_7006_1_1511 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 67921920)) (ec27162_7006_1_1987 B K))) (ec27162_7006_1_1512 B K (ec27162_7006_1_497 B K) ec27162_7006_1_523 (nat_lit 256) (ec27162_7006_1_1507 B K ec27162_7006_1_34 (ec27162_7006_1_497 B K) ec27162_7006_1_477 (ec27162_7006_1_1950 B K))) (ec27162_7006_1_2547 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2578 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.mul (Nat.succ (nat_lit 2559)) ec27162_7006_1_852) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1513 B K ec27162_7006_1_852 Bool.true (nat_lit 2559) (ec27162_7006_1_2573 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2586 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) ec27162_7006_1_1470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_907 ec27162_7006_1_1470) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1518 B K ec27162_7006_1_907 ec27162_7006_1_1470 Bool.true Bool.true (ec27162_7006_1_2578 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2672 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_185 ec27162_7006_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1503 ec27162_7006_1_936) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2484 A D κ H c B K S (ec27162_7006_1_2319 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2673 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1503 ec27162_7006_1_936) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2672 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit g in
theorem ec27162_7006_1_2679 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_7006_1_1674) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1674 Bool.false (nat_lit 6399) (ec27162_7006_1_2673 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2685 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1125 B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1380 ec27162_7006_1_1142) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_1125 B K) ec27162_7006_1_770 ec27162_7006_1_1380 ec27162_7006_1_1142 (ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_884 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2055 A D κ H c B K S) (ec27162_7006_1_2196 A D κ H c B K S)) (ec27162_7006_1_2568 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2699 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1378 ec27162_7006_1_1696) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2332 A D κ H c B K S (ec27162_7006_1_2531 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2713 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1378 ec27162_7006_1_1696) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2699 A D κ H c B K S (ec27162_7006_1_2147 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2718 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1821) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1821 Bool.false (nat_lit 12799) (ec27162_7006_1_2713 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2723 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1785 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1824 ec27162_7006_1_1785) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1824 ec27162_7006_1_1785 Bool.false Bool.true (ec27162_7006_1_2718 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2729 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add ec27162_7006_1_907 ec27162_7006_1_1470) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2586 A D κ H c B K g (ec27162_7006_1_2451 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2732 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_7006_1_286 (ec27162_7006_1_1044 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 67921920) ec27162_7006_1_326 (ec27162_7006_1_1472 B K) (Nat.add ec27162_7006_1_907 ec27162_7006_1_1470) ec27162_7006_1_286 (ec27162_7006_1_1044 B K) (Nat.mul (nat_lit 52693) ec27162_7006_1_499) (Nat.mul (nat_lit 2560) ec27162_7006_1_610) (ec27162_7006_1_1614 B K (nat_lit 52693) (ec27162_7006_1_2049 B K)) (ec27162_7006_1_1514 B K (ec27162_7006_1_1017 B K) ec27162_7006_1_610 (nat_lit 2560) (ec27162_7006_1_1511 B K ec27162_7006_1_133 (ec27162_7006_1_1017 B K) (ec27162_7006_1_819 B K) (ec27162_7006_1_1888 B K))) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2729 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2734 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.add ec27162_7006_1_577 ec27162_7006_1_630) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1588 B K ec27162_7006_1_286 (ec27162_7006_1_1044 B K) ec27162_7006_1_577 ec27162_7006_1_630 (ec27162_7006_1_1592 B K ec27162_7006_1_157 ec27162_7006_1_405 (nat_lit 52693) (ec27162_7006_1_1579 B K ec27162_7006_1_28 ec27162_7006_1_157 (ec27162_7006_1_1059 B K) (ec27162_7006_1_1909 B K))) (ec27162_7006_1_1591 B K (ec27162_7006_1_1017 B K) ec27162_7006_1_569 (nat_lit 2560) (ec27162_7006_1_1587 B K ec27162_7006_1_116 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1194 B K) (ec27162_7006_1_1585 B K))) (ec27162_7006_1_2732 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2736 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_7006_1_857) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1594 B K ec27162_7006_1_857 Bool.true (nat_lit 65535) (ec27162_7006_1_2734 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2737 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) ec27162_7006_1_1045 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.add ec27162_7006_1_905 ec27162_7006_1_1045) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1586 B K) ec27162_7006_1_905 ec27162_7006_1_1045 Bool.true Bool.true (ec27162_7006_1_2736 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2746 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1506 ec27162_7006_1_1680) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2452 A D κ H c B K S (ec27162_7006_1_2679 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2751 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.add ec27162_7006_1_905 ec27162_7006_1_1045) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2737 A D κ H c B K g (ec27162_7006_1_1594 B K ec27162_7006_1_988 Bool.true (nat_lit 2559) (ec27162_7006_1_1588 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_7006_1_1017 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_979 B K) ec27162_7006_1_277) ec27162_7006_1_637 ec27162_7006_1_771 (ec27162_7006_1_1592 B K (ec27162_7006_1_1017 B K) ec27162_7006_1_552 (nat_lit 65536) (ec27162_7006_1_1579 B K ec27162_7006_1_116 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1194 B K) (ec27162_7006_1_1585 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_1586 B K) (ec27162_7006_1_979 B K) ec27162_7006_1_277 ec27162_7006_1_328 ec27162_7006_1_571 (ec27162_7006_1_1587 B K (nat_lit 1) (ec27162_7006_1_979 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14484252672)) (ec27162_7006_1_1956 B K)) (ec27162_7006_1_1662 B K (nat_lit 1048576) (ec27162_7006_1_1954 B K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_7006_1_979 B K)).2.1 (ec27162_7006_1_2168 A D κ H c B K g))))

omit g in
theorem ec27162_7006_1_2756 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_7006_1_268 (ec27162_7006_1_1009 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) (Nat.add ec27162_7006_1_905 ec27162_7006_1_1045) ec27162_7006_1_268 (ec27162_7006_1_1009 B K) (Nat.mul (nat_lit 1501824) ec27162_7006_1_462) (Nat.mul (nat_lit 5) ec27162_7006_1_319) (ec27162_7006_1_1662 B K (nat_lit 1501824) (ec27162_7006_1_1954 B K)) (ec27162_7006_1_1592 B K (ec27162_7006_1_979 B K) ec27162_7006_1_319 (nat_lit 5) (ec27162_7006_1_1579 B K (nat_lit 1) (ec27162_7006_1_979 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14484252672)) (ec27162_7006_1_1956 B K))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2751 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2761 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1209 ec27162_7006_1_1626) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2508 A D κ H c B K S (ec27162_7006_1_2685 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2765 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1610 B K) (Nat.add ec27162_7006_1_454 ec27162_7006_1_525) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1610 B K) ec27162_7006_1_268 (ec27162_7006_1_1009 B K) ec27162_7006_1_454 ec27162_7006_1_525 (ec27162_7006_1_1617 B K ec27162_7006_1_157 ec27162_7006_1_343 (nat_lit 1501824) (ec27162_7006_1_1615 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6007336)) (ec27162_7006_1_1962 B K))) (ec27162_7006_1_1616 B K (ec27162_7006_1_979 B K) ec27162_7006_1_422 (nat_lit 5) (ec27162_7006_1_1611 B K ec27162_7006_1_18 (ec27162_7006_1_979 B K) ec27162_7006_1_489 (ec27162_7006_1_1923 B K))) (ec27162_7006_1_2756 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2766 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1610 B K) ec27162_7006_1_842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1610 B K) (Nat.add ec27162_7006_1_791 ec27162_7006_1_842) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1610 B K) ec27162_7006_1_791 ec27162_7006_1_842 Bool.true Bool.false (ec27162_7006_1_2765 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2770 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1610 B K) (Nat.add ec27162_7006_1_791 ec27162_7006_1_842) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2766 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1610 B K) ec27162_7006_1_806 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1610 B K) (ec27162_7006_1_979 B K) (ec27162_7006_1_1093 B K) ec27162_7006_1_400 ec27162_7006_1_561 (ec27162_7006_1_1615 B K ec27162_7006_1_18 (ec27162_7006_1_979 B K) ec27162_7006_1_489 (ec27162_7006_1_1923 B K)) (ec27162_7006_1_1611 B K ec27162_7006_1_149 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1192 B K) (ec27162_7006_1_1612 B K)) (ec27162_7006_1_1066 B K).1))

omit g in
theorem ec27162_7006_1_2779 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_7006_1_268 (ec27162_7006_1_1122 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) (Nat.add ec27162_7006_1_791 ec27162_7006_1_842) ec27162_7006_1_268 (ec27162_7006_1_1122 B K) (Nat.mul (nat_lit 1501824) ec27162_7006_1_351) (Nat.mul (nat_lit 5) ec27162_7006_1_522) (ec27162_7006_1_1616 B K ec27162_7006_1_157 ec27162_7006_1_351 (nat_lit 1501824) (ec27162_7006_1_1611 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6007336)) (ec27162_7006_1_1962 B K))) (ec27162_7006_1_1617 B K (ec27162_7006_1_1093 B K) ec27162_7006_1_522 (nat_lit 5) (ec27162_7006_1_1615 B K ec27162_7006_1_149 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1192 B K) (ec27162_7006_1_1612 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2770 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2783 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1365 B K) (Nat.add ec27162_7006_1_369 ec27162_7006_1_444) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1376 B K ec27162_7006_1_268 (ec27162_7006_1_1122 B K) ec27162_7006_1_369 ec27162_7006_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1365 B K) ec27162_7006_1_157 ec27162_7006_1_240 (nat_lit 1501824) (ec27162_7006_1_1370 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6007316)) (ec27162_7006_1_1792 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1365 B K) (ec27162_7006_1_1093 B K) ec27162_7006_1_364 (nat_lit 5) (ec27162_7006_1_1367 B K ec27162_7006_1_13 (ec27162_7006_1_1093 B K) ec27162_7006_1_403 (ec27162_7006_1_1364 B K))) (ec27162_7006_1_2779 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2784 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1365 B K) ec27162_7006_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1365 B K) (Nat.add ec27162_7006_1_739 ec27162_7006_1_516) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1365 B K) ec27162_7006_1_739 ec27162_7006_1_516 Bool.true Bool.true (ec27162_7006_1_2783 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2786 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1365 B K) (Nat.add ec27162_7006_1_739 ec27162_7006_1_516) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2784 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1365 B K) ec27162_7006_1_317 Bool.true (nat_lit 1501818) (ec27162_7006_1_1376 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1365 B K)) (ec27162_7006_1_1887 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec27162_7006_1_2790 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE ec27162_7006_1_157 (ec27162_7006_1_1093 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) (Nat.add ec27162_7006_1_739 ec27162_7006_1_516) ec27162_7006_1_157 (ec27162_7006_1_1093 B K) ec27162_7006_1_208 (ec27162_7006_1_152 ec27162_7006_1_13) (ec27162_7006_1_1887 B K) (ec27162_7006_1_1370 B K ec27162_7006_1_13 (ec27162_7006_1_1093 B K) ec27162_7006_1_403 (ec27162_7006_1_1364 B K)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27162_7006_1_2786 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2801 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1654 B K) (Nat.add ec27162_7006_1_338 ec27162_7006_1_404) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1654 B K) ec27162_7006_1_157 (ec27162_7006_1_1093 B K) ec27162_7006_1_338 ec27162_7006_1_404 (ec27162_7006_1_1651 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec27162_7006_1_1985 B K)) (ec27162_7006_1_1984 B K) (ec27162_7006_1_2790 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2807 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1654 B K) (Nat.add ec27162_7006_1_937 ec27162_7006_1_732) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1654 B K) ec27162_7006_1_937 ec27162_7006_1_732 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1654 B K) (ec27162_7006_1_1129 B K) (ec27162_7006_1_1181 B K) ec27162_7006_1_568 ec27162_7006_1_744 (ec27162_7006_1_1651 B K ec27162_7006_1_109 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1325 B K) (ec27162_7006_1_1652 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_1654 B K) (ec27162_7006_1_1093 B K) ec27162_7006_1_157 ec27162_7006_1_404 ec27162_7006_1_374 (ec27162_7006_1_1984 B K) (ec27162_7006_1_1659 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec27162_7006_1_1985 B K))) (ec27162_7006_1_992 B K)) (ec27162_7006_1_2801 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2812 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1129 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_7006_1_1093 B K)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) (Nat.add ec27162_7006_1_937 ec27162_7006_1_732) (ec27162_7006_1_1129 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_7006_1_1093 B K)) (ec27162_7006_1_256 ec27162_7006_1_109) (Nat.mul (nat_lit 2) ec27162_7006_1_456) (ec27162_7006_1_1659 B K ec27162_7006_1_109 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1325 B K) (ec27162_7006_1_1652 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1654 B K) (ec27162_7006_1_1093 B K) ec27162_7006_1_456 (nat_lit 2) (ec27162_7006_1_1651 B K ec27162_7006_1_43 (ec27162_7006_1_1093 B K) ec27162_7006_1_411 (ec27162_7006_1_1931 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2807 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2816 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec27162_7006_1_1093 B K)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec27162_7006_1_1129 B K) (ec27162_7006_1_1093 B K) (ec27162_7006_1_2169 A D κ H c B K g) (ec27162_7006_1_2812 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2830 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1818 ec27162_7006_1_1839) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2661 A D κ H c B K S (ec27162_7006_1_2746 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2839 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1209 ec27162_7006_1_1626) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2761 A D κ H c B K S (ec27162_7006_1_2816 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2840 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1764) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1764 Bool.true (nat_lit 12799) (ec27162_7006_1_2839 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2841 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1770 ec27162_7006_1_1924) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1770 ec27162_7006_1_1924 Bool.true Bool.false (ec27162_7006_1_2840 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2852 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1807 ec27162_7006_1_1949) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2821 A D κ H c B K S (ec27162_7006_1_2830 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2853 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_2081 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_2042 ec27162_7006_1_2081) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_2042 ec27162_7006_1_2081 Bool.true Bool.true (ec27162_7006_1_2852 A D κ H c B K S)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec24948_5651_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_37

@[reducible] noncomputable def ec24948_5651_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_1

@[reducible] noncomputable def ec24948_5651_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_17

@[reducible] noncomputable def ec24948_5651_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_5651_1_21

@[reducible] noncomputable def ec24948_5651_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_12

@[reducible] noncomputable def ec24948_5651_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_5651_1_30

@[reducible] noncomputable def ec24948_5651_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_95

@[reducible] noncomputable def ec24948_5651_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_92

@[reducible] noncomputable def ec24948_5651_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_105

@[reducible] noncomputable def ec24948_5651_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_108

@[reducible] noncomputable def ec24948_5651_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_150

@[reducible] noncomputable def ec24948_5651_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_146

@[reducible] noncomputable def ec24948_5651_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_191

@[reducible] noncomputable def ec24948_5651_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_224

@[reducible] noncomputable def ec24948_5651_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_246

@[reducible] noncomputable def ec24948_5651_1_597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539

@[reducible] noncomputable def ec24948_5651_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g)

@[reducible] noncomputable def ec24948_5651_1_609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_406 (ec24948_5651_1_456 g)

@[reducible] noncomputable def ec24948_5651_1_613 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)

@[reducible] noncomputable def ec24948_5651_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_176 g (ec24948_5651_1_551 g T)

@[reducible] noncomputable def ec24948_5651_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_609 g)

@[reducible] noncomputable def ec24948_5651_1_623 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_613 g T)

@[reducible] noncomputable def ec24948_5651_1_626 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_565 g T ec24948_5651_1_199

@[reducible] noncomputable def ec24948_5651_1_630 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (ec24948_5651_1_586 g)

@[reducible] noncomputable def ec24948_5651_1_632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec24948_5651_1_609 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec24948_5651_1_633 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_565 g T ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_565 g T ec24948_5651_1_229

@[reducible] noncomputable def ec24948_5651_1_641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_564 g)

@[reducible] noncomputable def ec24948_5651_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_630 g (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_149 (ec24948_5651_1_482 g T) (ec24948_5651_1_367 g T)

@[reducible] noncomputable def ec24948_5651_1_648 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_120 (ec24948_5651_1_407 g T) ec24948_5651_1_468

@[reducible] noncomputable def ec24948_5651_1_654 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_630 g ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_1 (ec24948_5651_1_484 g T) (ec24948_5651_1_430 g T)

@[reducible] noncomputable def ec24948_5651_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_37 (ec24948_5651_1_484 g T) (ec24948_5651_1_423 g T)

@[reducible] noncomputable def ec24948_5651_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_659 g T)

@[reducible] noncomputable def ec24948_5651_1_681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_642 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_687 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_582 g T (ec24948_5651_1_367 g T)

@[reducible] noncomputable def ec24948_5651_1_688 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_179 g (ec24948_5651_1_654 g)

@[reducible] noncomputable def ec24948_5651_1_689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_568 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_573 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_572 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_692 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_560 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_693 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_567 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_694 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_561 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_696 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_398 T (ec24948_5651_1_576 g T)

@[reducible] noncomputable def ec24948_5651_1_700 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (ec24948_5651_1_654 g)

@[reducible] noncomputable def ec24948_5651_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_245 (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T)

@[reducible] noncomputable def ec24948_5651_1_712 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) Int (ec24948_5651_1_330 g) ec24948_5651_1_93) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) Int (ec24948_5651_1_330 g) ec24948_5651_1_93) (@MvPolynomial.eval.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g)

@[reducible] noncomputable def ec24948_5651_1_729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_626 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_730 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_155 (ec24948_5651_1_712 g)

@[reducible] noncomputable def ec24948_5651_1_737 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (ec24948_5651_1_688 g)

@[reducible] noncomputable def ec24948_5651_1_738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_144) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_144 (ec24948_5651_1_248 g) (ec24948_5651_1_648 g T)

@[reducible] noncomputable def ec24948_5651_1_740 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_633 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_741 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_638 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_750 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g (ec24948_5651_1_543 g)

@[reducible] noncomputable def ec24948_5651_1_751 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_503 g (ec24948_5651_1_542 g)

@[reducible] noncomputable def ec24948_5651_1_756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_541 g)

@[reducible] noncomputable def ec24948_5651_1_757 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_544 g)

@[reducible] noncomputable def ec24948_5651_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g (ec24948_5651_1_561 g)

@[reducible] noncomputable def ec24948_5651_1_760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_503 g (ec24948_5651_1_572 g)

@[reducible] noncomputable def ec24948_5651_1_763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_696 g T) (ec24948_5651_1_215 g)

@[reducible] noncomputable def ec24948_5651_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec24948_5651_1_12 (ec24948_5651_1_535 g T) (ec24948_5651_1_509 g T)

@[reducible] noncomputable def ec24948_5651_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_554 g)

@[reducible] noncomputable def ec24948_5651_1_767 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_501 g (ec24948_5651_1_579 T)

@[reducible] noncomputable def ec24948_5651_1_768 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_494 g (ec24948_5651_1_581 T)

@[reducible] noncomputable def ec24948_5651_1_769 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_560 g)

@[reducible] noncomputable def ec24948_5651_1_770 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_569 g)

@[reducible] noncomputable def ec24948_5651_1_772 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_575 g)

@[reducible] noncomputable def ec24948_5651_1_774 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_236 (ec24948_5651_1_730 g)

@[reducible] noncomputable def ec24948_5651_1_785 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_5651_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec24948_5651_1_21 (ec24948_5651_1_457 g) (ec24948_5651_1_632 g)

@[reducible] noncomputable def ec24948_5651_1_786 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_105 (ec24948_5651_1_623 g T) ec24948_5651_1_469

@[reducible] noncomputable def ec24948_5651_1_787 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_500 g (ec24948_5651_1_626 g T)

@[reducible] noncomputable def ec24948_5651_1_791 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_500 g (ec24948_5651_1_638 g T)

@[reducible] noncomputable def ec24948_5651_1_795 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T)

@[reducible] noncomputable def ec24948_5651_1_799 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_768 g T)

@[reducible] noncomputable def ec24948_5651_1_802 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)

@[reducible] noncomputable def ec24948_5651_1_808 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec24948_5651_1_712 g) (ec24948_5651_1_372 g T)

@[reducible] noncomputable def ec24948_5651_1_809 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_582 g T (ec24948_5651_1_613 g T)

@[reducible] noncomputable def ec24948_5651_1_811 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_180 (ec24948_5651_1_333 g T) (ec24948_5651_1_738 g T)

@[reducible] noncomputable def ec24948_5651_1_812 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_255 (ec24948_5651_1_758 g) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_814 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_767 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_815 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_769 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_816 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_799 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_817 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_772 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_822 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_288 (ec24948_5651_1_730 g) (ec24948_5651_1_372 g T)

@[reducible] noncomputable def ec24948_5651_1_825 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_95) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_95 (ec24948_5651_1_535 g T) (ec24948_5651_1_667 g T)

@[reducible] noncomputable def ec24948_5651_1_827 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_92) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_92 (ec24948_5651_1_535 g T) (ec24948_5651_1_668 g T)

@[reducible] noncomputable def ec24948_5651_1_828 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_791 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_829 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_447 g T (Real.log (ec24948_5651_1_774 g))

@[reducible] noncomputable def ec24948_5651_1_842 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_494 g (ec24948_5651_1_757 g T)

@[reducible] noncomputable def ec24948_5651_1_844 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_288 (ec24948_5651_1_774 g) (ec24948_5651_1_372 g T)

@[reducible] noncomputable def ec24948_5651_1_847 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_750 g)

@[reducible] noncomputable def ec24948_5651_1_848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_501 g (ec24948_5651_1_756 g T)

@[reducible] noncomputable def ec24948_5651_1_851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_751 g)

@[reducible] noncomputable def ec24948_5651_1_852 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_758 g)

@[reducible] noncomputable def ec24948_5651_1_853 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_494 g (ec24948_5651_1_769 g T)

@[reducible] noncomputable def ec24948_5651_1_854 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_501 g (ec24948_5651_1_766 g T)

@[reducible] noncomputable def ec24948_5651_1_855 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_501 g (ec24948_5651_1_770 g T)

@[reducible] noncomputable def ec24948_5651_1_857 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_510 T (ec24948_5651_1_760 g)

@[reducible] noncomputable def ec24948_5651_1_861 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_150 (ec24948_5651_1_436 g T) (ec24948_5651_1_786 g T)

@[reducible] noncomputable def ec24948_5651_1_862 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_641 g (ec24948_5651_1_693 g)

@[reducible] noncomputable def ec24948_5651_1_863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_641 g (ec24948_5651_1_689 g)

@[reducible] noncomputable def ec24948_5651_1_864 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_641 g (ec24948_5651_1_690 g)

@[reducible] noncomputable def ec24948_5651_1_865 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_245 (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)

@[reducible] noncomputable def ec24948_5651_1_868 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_499 g (ec24948_5651_1_787 g T)

@[reducible] noncomputable def ec24948_5651_1_870 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_499 g (ec24948_5651_1_791 g T)

@[reducible] noncomputable def ec24948_5651_1_876 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_854 g T)

@[reducible] noncomputable def ec24948_5651_1_877 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_855 g T)

@[reducible] noncomputable def ec24948_5651_1_878 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_852 g T)

@[reducible] noncomputable def ec24948_5651_1_880 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_853 g T)

@[reducible] noncomputable def ec24948_5651_1_881 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_857 g T)

@[reducible] noncomputable def ec24948_5651_1_889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_649 T (ec24948_5651_1_729 g T)

@[reducible] noncomputable def ec24948_5651_1_899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_245 (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T)

@[reducible] noncomputable def ec24948_5651_1_900 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_851 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_901 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_877 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_902 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_878 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_904 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_876 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_906 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_881 g T ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_908 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec24948_5651_1_108 (ec24948_5651_1_613 g T) (ec24948_5651_1_764 g T)

@[reducible] noncomputable def ec24948_5651_1_917 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_868 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_921 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_870 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_935 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_191 (ec24948_5651_1_420 g) (ec24948_5651_1_861 g T)

@[reducible] noncomputable def ec24948_5651_1_951 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_146 (ec24948_5651_1_613 g T) (ec24948_5651_1_825 g T)

@[reducible] noncomputable def ec24948_5651_1_953 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_148) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_148 (ec24948_5651_1_613 g T) (ec24948_5651_1_827 g T)

@[reducible] noncomputable def ec24948_5651_1_959 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_217 (ec24948_5651_1_669 g T) (ec24948_5651_1_811 g T)

@[reducible] noncomputable def ec24948_5651_1_962 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_224 (ec24948_5651_1_278 g T) (ec24948_5651_1_935 g T)

@[reducible] noncomputable def ec24948_5651_1_972 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_799 g T (ec24948_5651_1_814 g T)

@[reducible] noncomputable def ec24948_5651_1_977 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_246) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_246 (ec24948_5651_1_333 g T) (ec24948_5651_1_962 g T)

@[reducible] noncomputable def ec24948_5651_1_983 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_163) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec24948_5651_1_163 (ec24948_5651_1_681 g T) (ec24948_5651_1_908 g T)

@[reducible] noncomputable def ec24948_5651_1_986 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_245 (ec24948_5651_1_763 g T) (ec24948_5651_1_865 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


