-- Prove2me | Definitions.hex_b6.hex_b1.Def_OAIQ844VE351
-- name    : OAIQ844VE351
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:58:22.276652+00:00
-- url     : https://prove2.me/theorems/b6b141aa-1452-5db6-a38c-0f9daa044307
-- title:
--   Definitions bundle OAIQ844VE351 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 132 declarations of OpenAI's Lean: 132 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE334`, `OAIQ844VE335`, `OAIQ844VE339`, `OAIQ844VE340`, `OAIQ844VE341` and `OAIQ844VE342` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE359`, `OAIQ844VE363`, `OAIQ844VE364` and `OAIQ844VE365`.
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
import Definitions.hex_50.hex_88.Def_OAIQ844VE334
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_27.hex_a9.Def_OAIQ844VE339
import Definitions.hex_58.hex_f3.Def_OAIQ844VE340
import Definitions.hex_b0.hex_20.Def_OAIQ844VE341
import Definitions.hex_a3.hex_8d.Def_OAIQ844VE342

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec27162_8072_1_2963 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) (Nat.add ec27162_8072_1_542 ec27162_8072_1_1116) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) (nat_lit 0) (ec27162_8072_1_268 ec27162_8072_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_8072_1_1722 B)) (ec27162_8072_1_1730 B ec27162_8072_1_117 (ec27162_8072_1_1349 B) (ec27162_8072_1_259 B) (ec27162_8072_1_1727 B)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1722 B) ec27162_8072_1_542 ec27162_8072_1_1116 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1722 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (nat_lit 0) ec27162_8072_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_1722 B)) (ec27162_8072_1_1720 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_8072_1_2518 B)) (ec27162_8072_1_2946 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_1722 B) B (ec27162_8072_1_1407 B) ec27162_8072_1_349 ec27162_8072_1_666 (ec27162_8072_1_1730 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_8072_1_2518 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1722 B) (ec27162_8072_1_1349 B) ec27162_8072_1_517 (nat_lit 10) (ec27162_8072_1_1720 B ec27162_8072_1_117 (ec27162_8072_1_1349 B) (ec27162_8072_1_259 B) (ec27162_8072_1_1727 B))) (ec27162_8072_1_2293 B)))

omit g in
theorem ec27162_8072_1_3478 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_1979 H B

omit g in
theorem ec27162_8072_1_3483 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_2893 H K

omit g in
theorem ec27162_8072_1_3530 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2057 H K

omit g in
theorem ec27162_8072_1_3562 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2354 H K

omit g in
theorem ec27162_8072_1_3616 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2231 H B

omit g in
theorem ec27162_8072_1_3629 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2056 H K

omit g in
theorem ec27162_8072_1_3672 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2946 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3673 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2963 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3693 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) d t :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)

omit g in
theorem ec27162_8072_1_3694 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)

omit g in
theorem ec27162_8072_1_3704 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_1180 (ec27162_8072_1_3468 H B) (ec27162_8072_1_3691 H B K θ) (ec27162_8072_1_3694 H B K θ)

omit g in
theorem ec27162_8072_1_3705 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_1127 (ec27162_8072_1_3604 H K) (ec27162_8072_1_3690 H B K θ) (ec27162_8072_1_3704 H B K θ)

omit g in
theorem ec27162_8072_1_3706 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_1089 (ec27162_8072_1_3595 H K) (ec27162_8072_1_3689 H B K θ) (ec27162_8072_1_3705 H B K θ)

omit g in
theorem ec27162_8072_1_3707 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_968 ec27162_8072_1_137 (ec27162_8072_1_3688 H B K θ) (ec27162_8072_1_3706 H B K θ)

omit g in
theorem ec27162_8072_1_3708 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_817 (ec27162_8072_1_3497 H K) (ec27162_8072_1_3687 H B θ) (ec27162_8072_1_3707 H B K θ)

omit g in
theorem ec27162_8072_1_3709 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_681 H (ec27162_8072_1_3686 H B θ) (ec27162_8072_1_3708 H B K θ)

omit g in
theorem ec27162_8072_1_3710 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_519 ec27162_8072_1_1179 (ec27162_8072_1_3685 H B θ) (ec27162_8072_1_3709 H B K θ)

omit g in
theorem ec27162_8072_1_3711 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_320 (ec27162_8072_1_3645 θ) (ec27162_8072_1_3682 H B θ) (ec27162_8072_1_3710 H B K θ)

omit g in
theorem ec27162_8072_1_3712 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_211 (ec27162_8072_1_3531 H B) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_211 (ec27162_8072_1_3646 θ) (ec27162_8072_1_3531 H B) (ec27162_8072_1_3711 H B K θ)

omit g in
theorem ec27162_8072_1_3713 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_52 (ec27162_8072_1_3589 H B) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3693 H B K θ ec27162_8072_1_52 ec27162_8072_1_276 (ec27162_8072_1_3589 H B) (ec27162_8072_1_3712 H B K θ)

omit g in
theorem ec27162_8072_1_3772 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_3515 H K

omit g in
theorem ec27162_8072_1_3949 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3672 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3950 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3673 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3987 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_3772 H K

omit g in
theorem ec27162_8072_1_4110 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3801 H K

omit g in
theorem ec27162_8072_1_4233 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3949 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4242 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3950 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4253 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) d t :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)

omit g in
theorem ec27162_8072_1_4255 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)

omit g in
theorem ec27162_8072_1_4270 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4253 B T ec27162_8072_1_358 (ec27162_8072_1_1343 B) (ec27162_8072_1_4194 B T) (ec27162_8072_1_4255 B T)

omit g in
theorem ec27162_8072_1_4271 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)

omit g in
theorem ec27162_8072_1_4272 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) d t :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)

omit g in
theorem ec27162_8072_1_4291 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4253 B T ec27162_8072_1_212 T (ec27162_8072_1_1616 B) (ec27162_8072_1_4270 B T)

omit g in
theorem ec27162_8072_1_4296 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4253 B T ec27162_8072_1_83 (ec27162_8072_1_1349 B) (ec27162_8072_1_239 B) (ec27162_8072_1_4291 B T)

omit g in
theorem ec27162_8072_1_4316 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1481 ec27162_8072_1_142 (ec27162_8072_1_4267 H c B T) (ec27162_8072_1_4271 H c B T)

omit g in
theorem ec27162_8072_1_4317 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1425 (ec27162_8072_1_4265 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1425 (ec27162_8072_1_108 H) (ec27162_8072_1_4265 H c B T) (ec27162_8072_1_4316 H c B T)

omit g in
theorem ec27162_8072_1_4318 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1362 (ec27162_8072_1_4264 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1362 ec27162_8072_1_141 (ec27162_8072_1_4264 H c B T) (ec27162_8072_1_4317 H c B T)

omit g in
theorem ec27162_8072_1_4320 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1333 (ec27162_8072_1_4012 T) (ec27162_8072_1_4261 H c B T) (ec27162_8072_1_4318 H c B T)

omit g in
theorem ec27162_8072_1_4321 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1288 (ec27162_8072_1_4248 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1288 ec27162_8072_1_131 (ec27162_8072_1_4248 H c B T) (ec27162_8072_1_4320 H c B T)

omit g in
theorem ec27162_8072_1_4322 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1262 (ec27162_8072_1_4151 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1262 (ec27162_8072_1_4180 H T) (ec27162_8072_1_4151 H c B) (ec27162_8072_1_4321 H c B T)

omit g in
theorem ec27162_8072_1_4324 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1202 (ec27162_8072_1_4150 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1202 ec27162_8072_1_148 (ec27162_8072_1_4150 H c B) (ec27162_8072_1_4322 H c B T)

omit g in
theorem ec27162_8072_1_4325 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1173 (ec27162_8072_1_4139 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1173 (ec27162_8072_1_1409 B) (ec27162_8072_1_4139 H c B) (ec27162_8072_1_4324 H c B T)

omit g in
theorem ec27162_8072_1_4326 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1126 (ec27162_8072_1_4131 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1126 ec27162_8072_1_1536 (ec27162_8072_1_4131 H c B) (ec27162_8072_1_4325 H c B T)

omit g in
theorem ec27162_8072_1_4327 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1065 (ec27162_8072_1_4138 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_1065 ec27162_8072_1_147 (ec27162_8072_1_4138 H c B) (ec27162_8072_1_4326 H c B T)

omit g in
theorem ec27162_8072_1_4330 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_980 (ec27162_8072_1_4147 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_980 ec27162_8072_1_137 (ec27162_8072_1_4147 H c B) (ec27162_8072_1_4327 H c B T)

omit g in
theorem ec27162_8072_1_4332 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_821 (ec27162_8072_1_4152 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_821 (ec27162_8072_1_7 c) (ec27162_8072_1_4152 H c B) (ec27162_8072_1_4330 H c B T)

omit g in
theorem ec27162_8072_1_4335 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_610 (ec27162_8072_1_4146 H c B) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_610 ec27162_8072_1_1179 (ec27162_8072_1_4146 H c B) (ec27162_8072_1_4332 H c B T)

omit g in
theorem ec27162_8072_1_4337 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_470 (ec27162_8072_1_4088 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_470 (ec27162_8072_1_109 B) (ec27162_8072_1_4088 H c) (ec27162_8072_1_4335 H c B T)

omit g in
theorem ec27162_8072_1_4339 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_294 (ec27162_8072_1_3974 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_294 (ec27162_8072_1_253 c) (ec27162_8072_1_3974 H c) (ec27162_8072_1_4337 H c B T)

omit g in
theorem ec27162_8072_1_4340 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_216 ec27162_8072_1_416 (ec27162_8072_1_4116 H c) (ec27162_8072_1_4339 H c B T)

omit g in
theorem ec27162_8072_1_4342 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_5 ec27162_8072_1_629 :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4272 H c B T ec27162_8072_1_5 (ec27162_8072_1_3958 H c) ec27162_8072_1_629 (ec27162_8072_1_4340 H c B T)

omit g in
theorem ec27162_8072_1_4398 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_3987 H K

omit g in
theorem ec27162_8072_1_4402 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4296 B T

omit g in
theorem ec27162_8072_1_4424 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4291 B T

omit g in
theorem ec27162_8072_1_4467 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4270 B T

omit g in
theorem ec27162_8072_1_4541 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4255 B T

omit g in
theorem ec27162_8072_1_4574 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1362 (ec27162_8072_1_4264 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4318 H c B T

omit g in
theorem ec27162_8072_1_4582 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4320 H c B T

omit g in
theorem ec27162_8072_1_4599 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4271 H c B T

omit g in
theorem ec27162_8072_1_4606 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1425 (ec27162_8072_1_4265 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4317 H c B T

omit g in
theorem ec27162_8072_1_4611 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4340 H c B T

omit g in
theorem ec27162_8072_1_4615 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4316 H c B T

omit g in
theorem ec27162_8072_1_4647 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4233 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4651 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4242 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4758 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4541 B T

omit g in
theorem ec27162_8072_1_4795 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4402 B T

omit g in
theorem ec27162_8072_1_4802 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4467 B T

omit g in
theorem ec27162_8072_1_4899 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4599 H c B T

omit g in
theorem ec27162_8072_1_4915 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4611 H c B T

omit g in
theorem ec27162_8072_1_4917 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4615 H c B T

omit g in
theorem ec27162_8072_1_4964 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4651 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4965 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4647 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5018 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4795 B T

omit g in
theorem ec27162_8072_1_5042 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4802 B T

omit g in
theorem ec27162_8072_1_5161 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_4758 B T

omit g in
theorem ec27162_8072_1_5187 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4899 H c B T

omit g in
theorem ec27162_8072_1_5197 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4915 H c B T

omit g in
theorem ec27162_8072_1_5219 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4917 H c B T

omit g in
theorem ec27162_8072_1_5263 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1349 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4964 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5272 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4965 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5385 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5018 B T

omit g in
theorem ec27162_8072_1_5403 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5161 B T

omit g in
theorem ec27162_8072_1_5476 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5042 B T

omit g in
theorem ec27162_8072_1_5493 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5219 H c B T

omit g in
theorem ec27162_8072_1_5509 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5197 H c B T

omit g in
theorem ec27162_8072_1_5519 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5187 H c B T

omit g in
theorem ec27162_8072_1_5572 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5272 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5617 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5403 B T

omit g in
theorem ec27162_8072_1_5645 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5476 B T

omit g in
theorem ec27162_8072_1_5752 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5385 B T

omit g in
theorem ec27162_8072_1_5807 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5509 H c B T

omit g in
theorem ec27162_8072_1_5826 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5493 H c B T

omit g in
theorem ec27162_8072_1_5827 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5519 H c B T

omit g in
theorem ec27162_8072_1_5879 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5572 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5915 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_83 (ec27162_8072_1_239 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5752 B T

omit g in
theorem ec27162_8072_1_5927 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5617 B T

omit g in
theorem ec27162_8072_1_5929 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_358 (ec27162_8072_1_4194 B T) :=
  fun (B T : Real) ↦ ec27162_8072_1_5645 B T

omit g in
theorem ec27162_8072_1_5949 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1481 (ec27162_8072_1_4267 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5826 H c B T

omit g in
theorem ec27162_8072_1_5950 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_216 (ec27162_8072_1_4116 H c) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5807 H c B T

omit g in
theorem ec27162_8072_1_5954 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5827 H c B T

omit g in
theorem ec27162_8072_1_5970 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5879 A D κ H c B K g

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

theorem ec24948_4418_1_1948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_762 ec24948_4418_1_1271) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_762 ec24948_4418_1_1271 Bool.false Bool.false (ec24948_4418_1_1936 g T a)

theorem ec24948_4418_1_2074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 6533939199)) ec24948_4418_1_1059) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1059 Bool.false (nat_lit 6533939199) (ec24948_4418_1_2065 g T a)

theorem ec24948_4418_1_2078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1076 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1068 ec24948_4418_1_1076) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1068 ec24948_4418_1_1076 Bool.false Bool.false (ec24948_4418_1_2074 g T a)

theorem ec24948_4418_1_2127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1364 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1338 ec24948_4418_1_1364) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1338 ec24948_4418_1_1364 Bool.false Bool.true (ec24948_4418_1_2124 g T hT a)

theorem ec24948_4418_1_2129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1309 ec24948_4418_1_1379) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1309 ec24948_4418_1_1379 Bool.false Bool.false (ec24948_4418_1_2126 g T a)

theorem ec24948_4418_1_2172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1068 ec24948_4418_1_1076) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2078 g T a (ec24948_4418_1_2063 g T a)

theorem ec24948_4418_1_2205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_762 ec24948_4418_1_1271) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1948 g T a (ec24948_4418_1_2172 g T a)

theorem ec24948_4418_1_2212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1309 ec24948_4418_1_1379) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2129 g T a (ec24948_4418_1_2174 g T hT a)

theorem ec24948_4418_1_2213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1439 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1435 ec24948_4418_1_1439) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1435 ec24948_4418_1_1439 Bool.false Bool.true (ec24948_4418_1_2212 g T hT a)

theorem ec24948_4418_1_2262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) (Nat.add ec24948_4418_1_1514 ec24948_4418_1_1521) (ec24948_4418_1_2247 g T a (ec24948_4418_1_2245 g T hT a (ec24948_4418_1_2251 g T a ec24948_4418_1_1418 ec24948_4418_1_1452 Bool.true Bool.true (ec24948_4418_1_2251 g T a ec24948_4418_1_1200 ec24948_4418_1_1391 Bool.true Bool.false (ec24948_4418_1_2255 g T a ec24948_4418_1_1195 Bool.true (nat_lit 56294995342131199) (ec24948_4418_1_2139 g T a (ec24948_4418_1_2260 g T hT a h))) (ec24948_4418_1_2209 g T hT a)) (ec24948_4418_1_2251 g T a ec24948_4418_1_1378 ec24948_4418_1_1384 Bool.false Bool.true (ec24948_4418_1_2166 g T a (ec24948_4418_1_2255 g T a ec24948_4418_1_1280 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2204 g T a (ec24948_4418_1_122 (ec24948_4418_1_2253 g T a) (ec24948_4418_1_2257 g T a) (ec24948_4418_1_2261 g T a h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) (Nat.add ec24948_4418_1_590 ec24948_4418_1_961) (ec24948_4418_1_2253 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_2257 g T a)) ec24948_4418_1_418 (Nat.mul (nat_lit 2) ec24948_4418_1_369) (ec24948_4418_1_2256 g T a) (ec24948_4418_1_1371 g T a (ec24948_4418_1_2257 g T a) ec24948_4418_1_369 (nat_lit 2) (ec24948_4418_1_2258 g T a ec24948_4418_1_42 (ec24948_4418_1_2257 g T a) (ec24948_4418_1_433 g T) (ec24948_4418_1_1498 g T a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec24948_4418_1_1370 g T a ec24948_4418_1_590 ec24948_4418_1_961 Bool.true Bool.true (ec24948_4418_1_1372 g T a (ec24948_4418_1_2248 g T) (ec24948_4418_1_2253 g T a) ec24948_4418_1_386 ec24948_4418_1_418 (ec24948_4418_1_2258 g T a ec24948_4418_1_88 (ec24948_4418_1_2248 g T) (ec24948_4418_1_1251 g T a) (ec24948_4418_1_1465 g T a)) (ec24948_4418_1_2256 g T a) (ec24948_4418_1_2259 g T a h)) (ec24948_4418_1_2239 g T hT a))))))) (ec24948_4418_1_2251 g T a ec24948_4418_1_1305 ec24948_4418_1_1303 Bool.true Bool.false (ec24948_4418_1_2255 g T a ec24948_4418_1_1302 Bool.true (nat_lit 858993459199) (ec24948_4418_1_2167 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec24948_4418_1_2249 g a)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt (ec24948_4418_1_2249 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2249 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_4418_1_2250 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2249 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2250 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_2249 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)).2.2.1 (ec24948_4418_1_1490 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt (ec24948_4418_1_2250 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2250 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_4418_1_2254 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2250 g a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_60 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_4418_1_2254 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_2250 g a) (ec24948_4418_1_60 T)).2.2.1 (ec24948_4418_1_801 T hT)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_2254 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_4418_1_2254 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_4418_1_2254 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_4418_1_2257 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_4418_1_2254 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_786 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_4418_1_2257 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_2254 g T a) (ec24948_4418_1_786 g)).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_786 g) (ec24948_4418_1_1528 g))) (ec24948_4418_1_1642 g T a (ec24948_4418_1_2252 g T a ec24948_4418_1_1457 ec24948_4418_1_1486 Bool.true Bool.true (ec24948_4418_1_2252 g T a ec24948_4418_1_1363 ec24948_4418_1_1416 Bool.true Bool.false (ec24948_4418_1_2252 g T a ec24948_4418_1_1239 ec24948_4418_1_1307 Bool.true Bool.false (ec24948_4418_1_2252 g T a ec24948_4418_1_1123 ec24948_4418_1_751 Bool.true Bool.true (ec24948_4418_1_1982 g T a (ec24948_4418_1_2259 g T a h)) (ec24948_4418_1_1945 g T a)) (ec24948_4418_1_2205 g T a)) (ec24948_4418_1_2223 g T a)) (ec24948_4418_1_2213 g T hT a (ec24948_4418_1_2127 g T hT a (ec24948_4418_1_2252 g T a ec24948_4418_1_1145 ec24948_4418_1_1325 Bool.true Bool.true (ec24948_4418_1_1473 g T a ec24948_4418_1_1135 Bool.true (nat_lit 65535) (ec24948_4418_1_1970 g T a (ec24948_4418_1_2260 g T hT a h))) (ec24948_4418_1_2252 g T a ec24948_4418_1_1231 ec24948_4418_1_1169 Bool.true Bool.true (ec24948_4418_1_2123 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec24948_4418_1_2253 g T a)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_2253 g T a) (ec24948_4418_1_2261 g T a h)))) (ec24948_4418_1_2240 g T hT a))))))))))))))))) (ec24948_4418_1_2232 g T a)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_4418_1_2263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T)) (ec24948_4418_1_2262 g T hT a)

theorem ec24948_4418_1_2264 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1197 g T a) (ec24948_4418_1_783 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1197 g T a) (ec24948_4418_1_783 g T)) (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1196 g T a) (ec24948_4418_1_773 g T)) (@Real.exp_le_exp (ec24948_4418_1_1196 g T a) (ec24948_4418_1_773 g T)) (ec24948_4418_1_2263 g T hT a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Helper rows are much smaller. -/
lemma tiny (hT : 0 < T) {z : g.σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ exp (exp (-390 * g.size) * g.height))
    (a : Bool) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤ exp (exp (-300 * g.size) * T * g.height) := by
  exact (ec24948_4418_1_1904 g T hT z hz a b (ec24948_4418_1_2264 g T hT a))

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

theorem ec4053_686_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_523 g) ec4053_686_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_523 g) (Nat.add ec4053_686_1_319 ec4053_686_1_337) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_523 g) ec4053_686_1_319 ec4053_686_1_337 Bool.false Bool.false (ec4053_686_1_742 g)

theorem ec4053_686_1_754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_523 g) (Nat.add ec4053_686_1_319 ec4053_686_1_337) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_743 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_523 g) ec4053_686_1_323 Bool.false (nat_lit 63) (ec4053_686_1_527 g ec4053_686_1_379 (ec4053_686_1_34 g) ec4053_686_1_200 ec4053_686_1_240 (ec4053_686_1_522 g ec4053_686_1_11 ec4053_686_1_379 ec4053_686_1_180 (ec4053_686_1_644 g)) (ec4053_686_1_515 g ec4053_686_1_42 (ec4053_686_1_34 g) ec4053_686_1_446 (ec4053_686_1_524 g)) (ec4053_686_1_723 g)))

theorem ec4053_686_1_760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_686_1_110 (ec4053_686_1_75 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_143 (ec4053_686_1_499 g) (Nat.add ec4053_686_1_319 ec4053_686_1_337) ec4053_686_1_110 (ec4053_686_1_75 g) ec4053_686_1_188 (Nat.mul (nat_lit 64) ec4053_686_1_239) (ec4053_686_1_530 g ec4053_686_1_81 ec4053_686_1_132 (nat_lit 2125) (ec4053_686_1_515 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec4053_686_1_671 g))) (ec4053_686_1_531 g (ec4053_686_1_34 g) ec4053_686_1_239 (nat_lit 64) (ec4053_686_1_522 g ec4053_686_1_42 (ec4053_686_1_34 g) ec4053_686_1_446 (ec4053_686_1_524 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_754 g)

theorem ec4053_686_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_386 g) (Nat.add ec4053_686_1_209 ec4053_686_1_261) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_395 g ec4053_686_1_110 (ec4053_686_1_75 g) ec4053_686_1_209 ec4053_686_1_261 (ec4053_686_1_396 g ec4053_686_1_81 ec4053_686_1_136 (nat_lit 2125) (ec4053_686_1_391 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec4053_686_1_631 g))) (ec4053_686_1_402 g (ec4053_686_1_34 g) ec4053_686_1_240 (nat_lit 64) (ec4053_686_1_383 g ec4053_686_1_42 (ec4053_686_1_34 g) (ec4053_686_1_289 g) (ec4053_686_1_392 g))) (ec4053_686_1_760 g)

theorem ec4053_686_1_762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_386 g) ec4053_686_1_336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_386 g) (Nat.add ec4053_686_1_333 ec4053_686_1_336) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_386 g) ec4053_686_1_333 ec4053_686_1_336 Bool.false Bool.false (ec4053_686_1_761 g)

theorem ec4053_686_1_772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_386 g) (Nat.add ec4053_686_1_333 ec4053_686_1_336) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_762 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_386 g) ec4053_686_1_320 Bool.false (nat_lit 63) (ec4053_686_1_395 g (ec4053_686_1_34 g) (ec4053_686_1_39 g) ec4053_686_1_239 ec4053_686_1_191 (ec4053_686_1_391 g ec4053_686_1_42 (ec4053_686_1_34 g) (ec4053_686_1_289 g) (ec4053_686_1_392 g)) (ec4053_686_1_383 g ec4053_686_1_11 (ec4053_686_1_39 g) ec4053_686_1_180 (ec4053_686_1_592 g)) (ec4053_686_1_725 g)))

theorem ec4053_686_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_686_1_110 (ec4053_686_1_77 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_143 (ec4053_686_1_350 g) ec4053_686_1_459 ec4053_686_1_110 (ec4053_686_1_77 g) ec4053_686_1_188 ec4053_686_1_226 (ec4053_686_1_402 g ec4053_686_1_81 ec4053_686_1_132 (nat_lit 2125) (ec4053_686_1_383 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec4053_686_1_631 g))) (ec4053_686_1_396 g (ec4053_686_1_39 g) ec4053_686_1_200 (nat_lit 64) (ec4053_686_1_391 g ec4053_686_1_11 (ec4053_686_1_39 g) ec4053_686_1_180 (ec4053_686_1_592 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_772 g)

theorem ec4053_686_1_782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) (Nat.add ec4053_686_1_192 ec4053_686_1_232) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_470 g) ec4053_686_1_110 (ec4053_686_1_77 g) ec4053_686_1_192 ec4053_686_1_232 (ec4053_686_1_483 g ec4053_686_1_81 ec4053_686_1_154 (nat_lit 2125) (ec4053_686_1_468 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768)) (ec4053_686_1_650 g))) (ec4053_686_1_479 g (ec4053_686_1_39 g) ec4053_686_1_169 (nat_lit 64) (ec4053_686_1_476 g ec4053_686_1_9 (ec4053_686_1_39 g) ec4053_686_1_175 (ec4053_686_1_628 g))) (ec4053_686_1_774 g)

theorem ec4053_686_1_783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) (Nat.mul (Nat.succ (nat_lit 1)) ec4053_686_1_317) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_477 g ec4053_686_1_317 Bool.false (nat_lit 1) (ec4053_686_1_782 g)

theorem ec4053_686_1_784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) ec4053_686_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) (Nat.add ec4053_686_1_334 ec4053_686_1_346) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_470 g) ec4053_686_1_334 ec4053_686_1_346 Bool.false Bool.false (ec4053_686_1_783 g)

theorem ec4053_686_1_787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) (Nat.add ec4053_686_1_334 ec4053_686_1_346) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_784 g (ec4053_686_1_477 g ec4053_686_1_332 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_686_1_470 g) (ec4053_686_1_78 g) (ec4053_686_1_299 g) ec4053_686_1_245 ec4053_686_1_248 (ec4053_686_1_483 g (ec4053_686_1_39 g) ec4053_686_1_212 (nat_lit 2) (ec4053_686_1_468 g ec4053_686_1_9 (ec4053_686_1_39 g) ec4053_686_1_175 (ec4053_686_1_628 g))) (ec4053_686_1_476 g ec4053_686_1_66 (ec4053_686_1_299 g) (ec4053_686_1_290 g) (ec4053_686_1_469 g)) (ec4053_686_1_250 g)))

theorem ec4053_686_1_792 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_686_1_110 (ec4053_686_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) (Nat.add ec4053_686_1_334 ec4053_686_1_346) ec4053_686_1_110 (ec4053_686_1_310 g) (Nat.mul (nat_lit 2125) ec4053_686_1_157) (Nat.mul (nat_lit 32) ec4053_686_1_244) (ec4053_686_1_479 g ec4053_686_1_81 ec4053_686_1_157 (nat_lit 2125) (ec4053_686_1_476 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768)) (ec4053_686_1_650 g))) (ec4053_686_1_483 g (ec4053_686_1_299 g) ec4053_686_1_244 (nat_lit 32) (ec4053_686_1_468 g ec4053_686_1_66 (ec4053_686_1_299 g) (ec4053_686_1_290 g) (ec4053_686_1_469 g))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_787 g)

theorem ec4053_686_1_799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.add ec4053_686_1_235 ec4053_686_1_280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_572 g T ec4053_686_1_110 (ec4053_686_1_310 g) ec4053_686_1_235 ec4053_686_1_280 (ec4053_686_1_576 g T ec4053_686_1_81 ec4053_686_1_183 (nat_lit 2125) (ec4053_686_1_570 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884)) (ec4053_686_1_694 g T))) (ec4053_686_1_571 g T (ec4053_686_1_299 g) ec4053_686_1_275 (nat_lit 32) (ec4053_686_1_567 g T ec4053_686_1_99 (ec4053_686_1_299 g) (ec4053_686_1_493 g T) (ec4053_686_1_566 g T))) (ec4053_686_1_792 g)

theorem ec4053_686_1_800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) ec4053_686_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.add ec4053_686_1_360 ec4053_686_1_507) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_574 g T ec4053_686_1_360 ec4053_686_1_507 Bool.false Bool.false (ec4053_686_1_799 g T)

theorem ec4053_686_1_828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.add ec4053_686_1_360 ec4053_686_1_507) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_800 g T (ec4053_686_1_574 g T ec4053_686_1_278 ec4053_686_1_433 Bool.false Bool.false (ec4053_686_1_575 g T ec4053_686_1_262 Bool.false (nat_lit 31) (ec4053_686_1_572 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_73 T) (nat_lit 0) ec4053_686_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_686_1_569 g T)) (ec4053_686_1_567 g T ec4053_686_1_0 (ec4053_686_1_73 T) ec4053_686_1_187 (ec4053_686_1_685 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_129 (ec4053_686_1_73 T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4053_686_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4053_686_1_81 (ec4053_686_1_36 T) (ec4053_686_1_652 T hT) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec4053_686_1_575 g T ec4053_686_1_420 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_686_1_569 g T) (ec4053_686_1_335 g T) (ec4053_686_1_357 g T) ec4053_686_1_353 ec4053_686_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4053_686_1_569 g T) (ec4053_686_1_299 g) (ec4053_686_1_73 T) ec4053_686_1_270 ec4053_686_1_236 (ec4053_686_1_570 g T ec4053_686_1_99 (ec4053_686_1_299 g) (ec4053_686_1_493 g T) (ec4053_686_1_566 g T)) (ec4053_686_1_570 g T ec4053_686_1_0 (ec4053_686_1_73 T) ec4053_686_1_187 (ec4053_686_1_685 g T))) (ec4053_686_1_567 g T ec4053_686_1_68 (ec4053_686_1_357 g T) (ec4053_686_1_306 T) (ec4053_686_1_662 g T)) (ec4053_686_1_730 g T hT))))

theorem ec4053_686_1_839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE ec4053_686_1_110 (ec4053_686_1_363 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) (Nat.add ec4053_686_1_360 ec4053_686_1_507) ec4053_686_1_110 (ec4053_686_1_363 g T) (Nat.mul (nat_lit 2125) ec4053_686_1_181) (Nat.mul (nat_lit 32) ec4053_686_1_258) (ec4053_686_1_571 g T ec4053_686_1_81 ec4053_686_1_181 (nat_lit 2125) (ec4053_686_1_567 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884)) (ec4053_686_1_694 g T))) (ec4053_686_1_576 g T (ec4053_686_1_357 g T) ec4053_686_1_258 (nat_lit 32) (ec4053_686_1_570 g T ec4053_686_1_68 (ec4053_686_1_357 g T) (ec4053_686_1_306 T) (ec4053_686_1_662 g T))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_828 g T hT)

theorem ec4053_686_1_850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) (Nat.add ec4053_686_1_174 ec4053_686_1_269) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_554 g T) ec4053_686_1_110 (ec4053_686_1_363 g T) ec4053_686_1_174 ec4053_686_1_269 (ec4053_686_1_560 g T ec4053_686_1_81 ec4053_686_1_152 (nat_lit 2125) (ec4053_686_1_558 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736)) (ec4053_686_1_679 g T))) (ec4053_686_1_559 g T (ec4053_686_1_357 g T) ec4053_686_1_228 (nat_lit 32) (ec4053_686_1_555 g T ec4053_686_1_47 (ec4053_686_1_357 g T) (ec4053_686_1_417 g T) (ec4053_686_1_557 g T))) (ec4053_686_1_839 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


