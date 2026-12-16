-- Prove2me | Definitions.hex_b0.hex_20.Def_OAIQ844VE341
-- name    : OAIQ844VE341
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:36:46.962489+00:00
-- url     : https://prove2.me/theorems/b02061d5-b331-5c36-b3dd-f69c4a2c7022
-- title:
--   Definitions bundle OAIQ844VE341 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 158 declarations of OpenAI's Lean: 1 definition and 157 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_645`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE322`, `OAIQ844VE323`, `OAIQ844VE324` and `OAIQ844VE325` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE349`, `OAIQ844VE351` and `OAIQ844VE352`.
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
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_51.hex_40.Def_OAIQ844VE317
import Definitions.hex_eb.hex_24.Def_OAIQ844VE320
import Definitions.hex_9b.hex_87.Def_OAIQ844VE321
import Definitions.hex_32.hex_82.Def_OAIQ844VE322
import Definitions.hex_73.hex_86.Def_OAIQ844VE323
import Definitions.hex_26.hex_80.Def_OAIQ844VE324
import Definitions.hex_7f.hex_ba.Def_OAIQ844VE325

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
theorem ec27162_8072_1_2894 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_2354 H K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996273705080)) (ec27162_8072_1_2879 H K)

omit g in
theorem ec27162_8072_1_3469 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_2738 H B

omit g in
theorem ec27162_8072_1_3474 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2599 H K

omit g in
theorem ec27162_8072_1_3480 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1942 H K

omit g in
theorem ec27162_8072_1_3513 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2347 H K

omit g in
theorem ec27162_8072_1_3522 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_2008 H B

omit g in
theorem ec27162_8072_1_3534 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2273 H K

omit g in
theorem ec27162_8072_1_3545 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_2701 H B

omit g in
theorem ec27162_8072_1_3553 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2243 H B

omit g in
theorem ec27162_8072_1_3718 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_3545 H B

omit g in
theorem ec27162_8072_1_3761 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3534 H K

omit g in
theorem ec27162_8072_1_3763 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3480 H K

omit g in
theorem ec27162_8072_1_3780 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_3553 H B

omit g in
theorem ec27162_8072_1_3807 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3474 H K

omit g in
theorem ec27162_8072_1_3825 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_3469 H B

omit g in
theorem ec27162_8072_1_3842 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3513 H K

omit g in
theorem ec27162_8072_1_3877 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_3522 H B

omit g in
theorem ec27162_8072_1_3966 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3761 H K

omit g in
theorem ec27162_8072_1_3969 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_3825 H B

omit g in
theorem ec27162_8072_1_4001 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_3780 H B

omit g in
theorem ec27162_8072_1_4031 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_3877 H B

omit g in
theorem ec27162_8072_1_4035 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3842 H K

omit g in
theorem ec27162_8072_1_4036 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3756 H K

omit g in
theorem ec27162_8072_1_4070 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_3718 H B

omit g in
theorem ec27162_8072_1_4092 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3807 H K

omit g in
theorem ec27162_8072_1_4119 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3763 H K

omit g in
theorem ec27162_8072_1_4376 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4031 H B

omit g in
theorem ec27162_8072_1_4388 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_3969 H B

omit g in
theorem ec27162_8072_1_4399 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_4001 H B

omit g in
theorem ec27162_8072_1_4439 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4035 H K

omit g in
theorem ec27162_8072_1_4470 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4036 H K

omit g in
theorem ec27162_8072_1_4505 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4119 H K

omit g in
theorem ec27162_8072_1_4516 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3966 H K

omit g in
theorem ec27162_8072_1_4526 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_4070 H B

omit g in
theorem ec27162_8072_1_4549 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4092 H K

omit g in
theorem ec27162_8072_1_4702 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_4399 H B

omit g in
theorem ec27162_8072_1_4715 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_4526 H B

omit g in
theorem ec27162_8072_1_4732 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4376 H B

omit g in
theorem ec27162_8072_1_4738 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4505 H K

omit g in
theorem ec27162_8072_1_4745 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4439 H K

omit g in
theorem ec27162_8072_1_4746 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_4388 H B

omit g in
theorem ec27162_8072_1_4760 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4549 H K

omit g in
theorem ec27162_8072_1_4798 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4470 H K

omit g in
theorem ec27162_8072_1_4839 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4516 H K

omit g in
theorem ec27162_8072_1_5025 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4839 H K

omit g in
theorem ec27162_8072_1_5036 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_4715 H B

omit g in
theorem ec27162_8072_1_5052 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4798 H K

omit g in
theorem ec27162_8072_1_5080 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_4702 H B

omit g in
theorem ec27162_8072_1_5092 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4738 H K

omit g in
theorem ec27162_8072_1_5097 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4745 H K

omit g in
theorem ec27162_8072_1_5133 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_4746 H B

omit g in
theorem ec27162_8072_1_5170 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4732 H B

omit g in
theorem ec27162_8072_1_5320 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5080 H B

omit g in
theorem ec27162_8072_1_5339 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5092 H K

omit g in
theorem ec27162_8072_1_5365 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5025 H K

omit g in
theorem ec27162_8072_1_5405 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5097 H K

omit g in
theorem ec27162_8072_1_5429 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_5133 H B

omit g in
theorem ec27162_8072_1_5462 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5052 H K

omit g in
theorem ec27162_8072_1_5464 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5170 H B

omit g in
theorem ec27162_8072_1_5474 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_5036 H B

omit g in
theorem ec27162_8072_1_5616 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5462 H K

omit g in
theorem ec27162_8072_1_5631 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5339 H K

omit g in
theorem ec27162_8072_1_5691 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5464 H B

omit g in
theorem ec27162_8072_1_5694 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_5474 H B

omit g in
theorem ec27162_8072_1_5722 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_5429 H B

omit g in
theorem ec27162_8072_1_5764 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5320 H B

omit g in
theorem ec27162_8072_1_5766 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5405 H K

omit g in
theorem ec27162_8072_1_5778 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5365 H K

omit g in
theorem ec27162_8072_1_6002 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_5694 H B

omit g in
theorem ec27162_8072_1_6019 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5691 H B

omit g in
theorem ec27162_8072_1_6023 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5778 H K

omit g in
theorem ec27162_8072_1_6024 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5766 H K

omit g in
theorem ec27162_8072_1_6050 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_5722 H B

omit g in
theorem ec27162_8072_1_6100 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5764 H B

omit g in
theorem ec27162_8072_1_6104 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5616 H K

omit g in
theorem ec27162_8072_1_6141 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5631 H K

omit g in
theorem ec27162_8072_1_6196 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6019 H B

omit g in
theorem ec27162_8072_1_6224 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6104 H K

omit g in
theorem ec27162_8072_1_6225 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6141 H K

omit g in
theorem ec27162_8072_1_6292 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_6050 H B

omit g in
theorem ec27162_8072_1_6301 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6024 H K

omit g in
theorem ec27162_8072_1_6313 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6100 H B

omit g in
theorem ec27162_8072_1_6336 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6002 H B

omit g in
theorem ec27162_8072_1_6339 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6023 H K

omit g in
theorem ec27162_8072_1_6422 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6339 H K

omit g in
theorem ec27162_8072_1_6425 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6313 H B

omit g in
theorem ec27162_8072_1_6427 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6224 H K

omit g in
theorem ec27162_8072_1_6430 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6301 H K

omit g in
theorem ec27162_8072_1_6466 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6196 H B

omit g in
theorem ec27162_8072_1_6487 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6336 H B

omit g in
theorem ec27162_8072_1_6499 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_6292 H B

omit g in
theorem ec27162_8072_1_6501 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6225 H K

omit g in
theorem ec27162_8072_1_6614 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_6499 H B

omit g in
theorem ec27162_8072_1_6618 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6422 H K

omit g in
theorem ec27162_8072_1_6628 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6487 H B

omit g in
theorem ec27162_8072_1_6639 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6427 H K

omit g in
theorem ec27162_8072_1_6651 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6466 H B

omit g in
theorem ec27162_8072_1_6684 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6425 H B

omit g in
theorem ec27162_8072_1_6699 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6430 H K

omit g in
theorem ec27162_8072_1_6718 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6501 H K

omit g in
theorem ec27162_8072_1_6774 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6639 H K

omit g in
theorem ec27162_8072_1_6806 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6718 H K

omit g in
theorem ec27162_8072_1_6811 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6628 H B

omit g in
theorem ec27162_8072_1_6815 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6651 H B

omit g in
theorem ec27162_8072_1_6823 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6618 H K

omit g in
theorem ec27162_8072_1_6875 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_6614 H B

omit g in
theorem ec27162_8072_1_6877 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6684 H B

omit g in
theorem ec27162_8072_1_6882 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6699 H K

omit g in
theorem ec27162_8072_1_6973 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6811 H B

omit g in
theorem ec27162_8072_1_7001 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_6875 H B

omit g in
theorem ec27162_8072_1_7041 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6774 H K

omit g in
theorem ec27162_8072_1_7047 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6815 H B

omit g in
theorem ec27162_8072_1_7052 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6882 H K

omit g in
theorem ec27162_8072_1_7088 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6823 H K

omit g in
theorem ec27162_8072_1_7096 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6806 H K

omit g in
theorem ec27162_8072_1_7107 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6877 H B

omit g in
theorem ec27162_8072_1_7161 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7088 H K

omit g in
theorem ec27162_8072_1_7162 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7047 H B

omit g in
theorem ec27162_8072_1_7167 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_7001 H B

omit g in
theorem ec27162_8072_1_7213 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7041 H K

omit g in
theorem ec27162_8072_1_7233 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7107 H B

omit g in
theorem ec27162_8072_1_7255 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7096 H K

omit g in
theorem ec27162_8072_1_7266 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_6973 H B

omit g in
theorem ec27162_8072_1_7288 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7052 H K

omit g in
theorem ec27162_8072_1_7344 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7255 H K

omit g in
theorem ec27162_8072_1_7353 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7288 H K

omit g in
theorem ec27162_8072_1_7357 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_7167 H B

omit g in
theorem ec27162_8072_1_7390 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7213 H K

omit g in
theorem ec27162_8072_1_7410 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7161 H K

omit g in
theorem ec27162_8072_1_7443 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7162 H B

omit g in
theorem ec27162_8072_1_7453 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_7266 H B

omit g in
theorem ec27162_8072_1_7471 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7233 H B

omit g in
theorem ec27162_8072_1_7633 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7390 H K

omit g in
theorem ec27162_8072_1_7637 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_7453 H B

omit g in
theorem ec27162_8072_1_7638 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7353 H K

omit g in
theorem ec27162_8072_1_7640 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7443 H B

omit g in
theorem ec27162_8072_1_7641 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7344 H K

omit g in
theorem ec27162_8072_1_7643 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7471 H B

omit g in
theorem ec27162_8072_1_7646 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7410 H K

omit g in
theorem ec27162_8072_1_7647 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_7357 H B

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

theorem ec24948_4418_1_1707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_1247 g T a) ec24948_4418_1_814 → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_905 ec24948_4418_1_814) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1481 g T a (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) ec24948_4418_1_905 ec24948_4418_1_814 (ec24948_4418_1_1686 g T a)

theorem ec24948_4418_1_1764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) ec24948_4418_1_178 ec24948_4418_1_712 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) (Nat.add ec24948_4418_1_876 ec24948_4418_1_712) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1476 g T a (ec24948_4418_1_1245 g T a) ec24948_4418_1_178 ec24948_4418_1_876 ec24948_4418_1_712 (ec24948_4418_1_1751 g T a)

theorem ec24948_4418_1_1818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_1247 g T a))) (Nat.mul (nat_lit 65536) ec24948_4418_1_825) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1479 g T a (ec24948_4418_1_1247 g T a) ec24948_4418_1_825 (nat_lit 65536) (ec24948_4418_1_1797 g T a)

theorem ec24948_4418_1_1839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) ec24948_4418_1_1084 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_1247 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_845 ec24948_4418_1_1084) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1481 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_1247 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) ec24948_4418_1_845 ec24948_4418_1_1084 (ec24948_4418_1_1818 g T a)

theorem ec24948_4418_1_1840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_787 g T) ec24948_4418_1_902 → @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1180 ec24948_4418_1_902) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_764 g T) (ec24948_4418_1_787 g T) ec24948_4418_1_1180 ec24948_4418_1_902 (ec24948_4418_1_1822 g T a)

theorem ec24948_4418_1_1925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec24948_4418_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_715) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_164 (nat_lit 0) ec24948_4418_1_715 (ec24948_4418_1_1480 g T a) (ec24948_4418_1_1913 g T a)

theorem ec24948_4418_1_1926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_715) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1925 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec24948_4418_1_1927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_4418_1_121) (Nat.mul (nat_lit 1048576) ec24948_4418_1_699) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1477 g T a ec24948_4418_1_121 ec24948_4418_1_699 (nat_lit 1048576) (ec24948_4418_1_1918 g T a)

theorem ec24948_4418_1_1936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_731) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_731 Bool.false (nat_lit 65535) (ec24948_4418_1_1926 g T a)

theorem ec24948_4418_1_1970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_905 ec24948_4418_1_814) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1707 g T a (ec24948_4418_1_1796 g T a)

theorem ec24948_4418_1_1979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1180 ec24948_4418_1_902) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1840 g T a (ec24948_4418_1_1685 g T a)

theorem ec24948_4418_1_1980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1180 ec24948_4418_1_902) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1979 g T a (ec24948_4418_1_1334 g T hT)

theorem ec24948_4418_1_1989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1274) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1274 Bool.false (nat_lit 65535) (ec24948_4418_1_1980 g T hT a)

theorem ec24948_4418_1_1993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1278 ec24948_4418_1_1144) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1278 ec24948_4418_1_1144 Bool.false Bool.false (ec24948_4418_1_1989 g T hT a)

theorem ec24948_4418_1_2045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) (Nat.add ec24948_4418_1_876 ec24948_4418_1_712) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1764 g T a (ec24948_4418_1_1927 g T a)

theorem ec24948_4418_1_2123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_1247 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1245 g T a) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_845 ec24948_4418_1_1084) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1839 g T a (ec24948_4418_1_2045 g T a)

theorem ec24948_4418_1_2124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1278 ec24948_4418_1_1144) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1993 g T hT a (ec24948_4418_1_1957 g T hT a)

@[reducible] noncomputable def ec24948_5651_1_645 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_217

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


