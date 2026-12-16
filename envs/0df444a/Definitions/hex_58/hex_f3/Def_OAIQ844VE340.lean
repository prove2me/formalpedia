-- Prove2me | Definitions.hex_58.hex_f3.Def_OAIQ844VE340
-- name    : OAIQ844VE340
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:40:39.562178+00:00
-- url     : https://prove2.me/theorems/58f3f4e7-a1b7-568e-b0d1-085593cceb3c
-- title:
--   Definitions bundle OAIQ844VE340 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 156 declarations of OpenAI's Lean: 13 definitions and 143 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1363`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1379`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1457`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1486`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE319`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE322`, `OAIQ844VE323` and `OAIQ844VE325` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE351` and `OAIQ844VE352`.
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
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_3c.hex_2e.Def_OAIQ844VE319
import Definitions.hex_eb.hex_24.Def_OAIQ844VE320
import Definitions.hex_9b.hex_87.Def_OAIQ844VE321
import Definitions.hex_32.hex_82.Def_OAIQ844VE322
import Definitions.hex_73.hex_86.Def_OAIQ844VE323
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
theorem ec27162_8072_1_2543 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_1478 H K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996273704972)) (ec27162_8072_1_2323 H K)

omit g in
theorem ec27162_8072_1_2844 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_2268 H K ec27162_8072_1_18 ec27162_8072_1_416 ec27162_8072_1_658 (ec27162_8072_1_2798 H K)

omit g in
theorem ec27162_8072_1_2872 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2239 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22356520)) (ec27162_8072_1_2839 H B)

omit g in
theorem ec27162_8072_1_3476 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2604 H B

omit g in
theorem ec27162_8072_1_3495 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_162 (ec27162_8072_1_1354 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2749 H K

omit g in
theorem ec27162_8072_1_3512 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2643 H K

omit g in
theorem ec27162_8072_1_3516 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2063 H K

omit g in
theorem ec27162_8072_1_3525 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_2709 H K

omit g in
theorem ec27162_8072_1_3557 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_2790 H B

omit g in
theorem ec27162_8072_1_3561 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_2712 H K

omit g in
theorem ec27162_8072_1_3622 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2751 H K

omit g in
theorem ec27162_8072_1_3625 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_2844 H K

omit g in
theorem ec27162_8072_1_3719 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3516 H K

omit g in
theorem ec27162_8072_1_3723 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_3476 H B

omit g in
theorem ec27162_8072_1_3724 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_3625 H K

omit g in
theorem ec27162_8072_1_3735 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3512 H K

omit g in
theorem ec27162_8072_1_3767 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_3525 H K

omit g in
theorem ec27162_8072_1_3777 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_3533 H K

omit g in
theorem ec27162_8072_1_3795 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_3557 H B

omit g in
theorem ec27162_8072_1_3805 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3622 H K

omit g in
theorem ec27162_8072_1_3962 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_3767 H K

omit g in
theorem ec27162_8072_1_3983 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3735 H K

omit g in
theorem ec27162_8072_1_3999 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_3723 H B

omit g in
theorem ec27162_8072_1_4009 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3805 H K

omit g in
theorem ec27162_8072_1_4041 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_3777 H K

omit g in
theorem ec27162_8072_1_4100 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3719 H K

omit g in
theorem ec27162_8072_1_4102 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_3724 H K

omit g in
theorem ec27162_8072_1_4129 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_3795 H B

omit g in
theorem ec27162_8072_1_4378 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4009 H K

omit g in
theorem ec27162_8072_1_4380 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_4102 H K

omit g in
theorem ec27162_8072_1_4404 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3983 H K

omit g in
theorem ec27162_8072_1_4429 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_3999 H B

omit g in
theorem ec27162_8072_1_4485 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_3962 H K

omit g in
theorem ec27162_8072_1_4502 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4100 H K

omit g in
theorem ec27162_8072_1_4517 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_4129 H B

omit g in
theorem ec27162_8072_1_4540 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_4041 H K

omit g in
theorem ec27162_8072_1_4709 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_4485 H K

omit g in
theorem ec27162_8072_1_4712 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_4429 H B

omit g in
theorem ec27162_8072_1_4749 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_4380 H K

omit g in
theorem ec27162_8072_1_4804 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_4540 H K

omit g in
theorem ec27162_8072_1_4811 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4378 H K

omit g in
theorem ec27162_8072_1_4816 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4502 H K

omit g in
theorem ec27162_8072_1_4834 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_4517 H B

omit g in
theorem ec27162_8072_1_4843 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4404 H K

omit g in
theorem ec27162_8072_1_5013 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4816 H K

omit g in
theorem ec27162_8072_1_5051 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4843 H K

omit g in
theorem ec27162_8072_1_5071 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4811 H K

omit g in
theorem ec27162_8072_1_5089 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_4709 H K

omit g in
theorem ec27162_8072_1_5136 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_4749 H K

omit g in
theorem ec27162_8072_1_5160 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_4804 H K

omit g in
theorem ec27162_8072_1_5171 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_4834 H B

omit g in
theorem ec27162_8072_1_5172 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_4712 H B

omit g in
theorem ec27162_8072_1_5383 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5013 H K

omit g in
theorem ec27162_8072_1_5387 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_5171 H B

omit g in
theorem ec27162_8072_1_5401 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5160 H K

omit g in
theorem ec27162_8072_1_5440 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5051 H K

omit g in
theorem ec27162_8072_1_5443 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_5136 H K

omit g in
theorem ec27162_8072_1_5466 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5071 H K

omit g in
theorem ec27162_8072_1_5478 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_5089 H K

omit g in
theorem ec27162_8072_1_5637 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5440 H K

omit g in
theorem ec27162_8072_1_5638 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_5443 H K

omit g in
theorem ec27162_8072_1_5648 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5401 H K

omit g in
theorem ec27162_8072_1_5672 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5466 H K

omit g in
theorem ec27162_8072_1_5683 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_5387 H B

omit g in
theorem ec27162_8072_1_5761 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5383 H K

omit g in
theorem ec27162_8072_1_5777 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_5478 H K

omit g in
theorem ec27162_8072_1_6027 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5672 H K

omit g in
theorem ec27162_8072_1_6072 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5637 H K

omit g in
theorem ec27162_8072_1_6091 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5648 H K

omit g in
theorem ec27162_8072_1_6122 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_5638 H K

omit g in
theorem ec27162_8072_1_6133 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_5777 H K

omit g in
theorem ec27162_8072_1_6135 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5761 H K

omit g in
theorem ec27162_8072_1_6143 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_5683 H B

omit g in
theorem ec27162_8072_1_6193 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_6133 H K

omit g in
theorem ec27162_8072_1_6206 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6091 H K

omit g in
theorem ec27162_8072_1_6251 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_6122 H K

omit g in
theorem ec27162_8072_1_6262 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6027 H K

omit g in
theorem ec27162_8072_1_6318 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6072 H K

omit g in
theorem ec27162_8072_1_6331 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6135 H K

omit g in
theorem ec27162_8072_1_6332 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_6143 H B

omit g in
theorem ec27162_8072_1_6452 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_6332 H B

omit g in
theorem ec27162_8072_1_6468 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6262 H K

omit g in
theorem ec27162_8072_1_6488 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_6193 H K

omit g in
theorem ec27162_8072_1_6493 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6206 H K

omit g in
theorem ec27162_8072_1_6510 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6318 H K

omit g in
theorem ec27162_8072_1_6513 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_6251 H K

omit g in
theorem ec27162_8072_1_6530 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6331 H K

omit g in
theorem ec27162_8072_1_6612 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6493 H K

omit g in
theorem ec27162_8072_1_6620 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_6452 H B

omit g in
theorem ec27162_8072_1_6648 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6510 H K

omit g in
theorem ec27162_8072_1_6695 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6468 H K

omit g in
theorem ec27162_8072_1_6696 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_6513 H K

omit g in
theorem ec27162_8072_1_6716 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_6488 H K

omit g in
theorem ec27162_8072_1_6720 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6530 H K

omit g in
theorem ec27162_8072_1_6773 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_6696 H K

omit g in
theorem ec27162_8072_1_6800 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6612 H K

omit g in
theorem ec27162_8072_1_6802 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_6716 H K

omit g in
theorem ec27162_8072_1_6838 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_6620 H B

omit g in
theorem ec27162_8072_1_6871 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6648 H K

omit g in
theorem ec27162_8072_1_6872 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6720 H K

omit g in
theorem ec27162_8072_1_6917 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6695 H K

omit g in
theorem ec27162_8072_1_6995 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6800 H K

omit g in
theorem ec27162_8072_1_7019 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_6802 H K

omit g in
theorem ec27162_8072_1_7024 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6872 H K

omit g in
theorem ec27162_8072_1_7033 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_6773 H K

omit g in
theorem ec27162_8072_1_7036 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_6838 H B

omit g in
theorem ec27162_8072_1_7042 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6917 H K

omit g in
theorem ec27162_8072_1_7043 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6871 H K

omit g in
theorem ec27162_8072_1_7163 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6995 H K

omit g in
theorem ec27162_8072_1_7191 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_7036 H B

omit g in
theorem ec27162_8072_1_7199 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7042 H K

omit g in
theorem ec27162_8072_1_7205 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_7019 H K

omit g in
theorem ec27162_8072_1_7222 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7043 H K

omit g in
theorem ec27162_8072_1_7223 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7024 H K

omit g in
theorem ec27162_8072_1_7243 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_7033 H K

omit g in
theorem ec27162_8072_1_7277 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7062 H K

omit g in
theorem ec27162_8072_1_7290 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6965 H K

omit g in
theorem ec27162_8072_1_7346 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7222 H K

omit g in
theorem ec27162_8072_1_7360 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_7243 H K

omit g in
theorem ec27162_8072_1_7368 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_7191 H B

omit g in
theorem ec27162_8072_1_7375 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7290 H K

omit g in
theorem ec27162_8072_1_7391 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7163 H K

omit g in
theorem ec27162_8072_1_7447 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7277 H K

omit g in
theorem ec27162_8072_1_7454 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7223 H K

omit g in
theorem ec27162_8072_1_7461 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7199 H K

omit g in
theorem ec27162_8072_1_7476 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_7205 H K

omit g in
theorem ec27162_8072_1_7571 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7461 H K

omit g in
theorem ec27162_8072_1_7572 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_7476 H K

omit g in
theorem ec27162_8072_1_7582 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7391 H K

omit g in
theorem ec27162_8072_1_7593 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_7368 H B

omit g in
theorem ec27162_8072_1_7601 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7375 H K

omit g in
theorem ec27162_8072_1_7604 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_18 ec27162_8072_1_658 :=
  fun (H K : Real) ↦ ec27162_8072_1_7360 H K

omit g in
theorem ec27162_8072_1_7610 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7346 H K

omit g in
theorem ec27162_8072_1_7615 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7447 H K

omit g in
theorem ec27162_8072_1_7616 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7454 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

@[reducible] noncomputable def ec24948_4418_1_1059 :
    Nat :=
  Nat.add ec24948_4418_1_770 ec24948_4418_1_759

@[reducible] noncomputable def ec24948_4418_1_1068 :
    Nat :=
  ec24948_4418_1_1 ec24948_4418_1_1059

@[reducible] noncomputable def ec24948_4418_1_1239 :
    Nat :=
  Nat.add ec24948_4418_1_1123 ec24948_4418_1_751

@[reducible] noncomputable def ec24948_4418_1_1271 :
    Nat :=
  Nat.add ec24948_4418_1_1068 ec24948_4418_1_1076

@[reducible] noncomputable def ec24948_4418_1_1307 :
    Nat :=
  Nat.add ec24948_4418_1_762 ec24948_4418_1_1271

@[reducible] noncomputable def ec24948_4418_1_1325 :
    Nat :=
  Nat.add ec24948_4418_1_1231 ec24948_4418_1_1169

@[reducible] noncomputable def ec24948_4418_1_1363 :
    Nat :=
  Nat.add ec24948_4418_1_1239 ec24948_4418_1_1307

@[reducible] noncomputable def ec24948_4418_1_1364 :
    Nat :=
  Nat.add ec24948_4418_1_1145 ec24948_4418_1_1325

@[reducible] noncomputable def ec24948_4418_1_1379 :
    Nat :=
  Nat.add ec24948_4418_1_1098 ec24948_4418_1_1347

@[reducible] noncomputable def ec24948_4418_1_1435 :
    Nat :=
  Nat.add ec24948_4418_1_1309 ec24948_4418_1_1379

@[reducible] noncomputable def ec24948_4418_1_1439 :
    Nat :=
  Nat.add ec24948_4418_1_1338 ec24948_4418_1_1364

@[reducible] noncomputable def ec24948_4418_1_1457 :
    Nat :=
  Nat.add ec24948_4418_1_1363 ec24948_4418_1_1416

@[reducible] noncomputable def ec24948_4418_1_1486 :
    Nat :=
  Nat.add ec24948_4418_1_1435 ec24948_4418_1_1439

theorem ec24948_4418_1_1640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261357568130760048668) ec24948_4418_1_671 (Nat.add (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) (Nat.mul (Nat.succ n) (Nat.add (ec24948_4418_1_687 ec24948_4418_1_607) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_1207 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_1207 g T a) (nat_lit 0) (ec24948_4418_1_687 ec24948_4418_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_4418_1_1472 g T a)) (ec24948_4418_1_1468 g T a ec24948_4418_1_607 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_1454 g T a) (ec24948_4418_1_1533 g T a))

theorem ec24948_4418_1_1641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261357568130760048668) ec24948_4418_1_671 (Nat.add (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (ec24948_4418_1_687 ec24948_4418_1_607) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_1207 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1640 g T a (nat_lit 1)

theorem ec24948_4418_1_1642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (Nat.add ec24948_4418_1_1457 ec24948_4418_1_1486) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_1207 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1641 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_4418_1_1904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec24948_4418_1_1197 g T a) (ec24948_4418_1_783 g T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (ec24948_4418_1_783 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ @LE.le.trans.{0} Real Real.instPreorder (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (ec24948_4418_1_1197 g T a) (ec24948_4418_1_783 g T) (ec24948_4418_1_1901 g T hT z hz a b)

theorem ec24948_4418_1_1934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_699) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1481 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_699 (ec24948_4418_1_1480 g T a) (ec24948_4418_1_1918 g T a)

theorem ec24948_4418_1_1935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_699) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1934 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_4418_1_1945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65339391999998951423)) ec24948_4418_1_719) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_719 Bool.true (nat_lit 65339391999998951423) (ec24948_4418_1_1935 g T a)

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

theorem ec4053_686_1_742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_523 g) (Nat.add ec4053_686_1_209 ec4053_686_1_247) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_527 g ec4053_686_1_110 ec4053_686_1_387 ec4053_686_1_209 ec4053_686_1_247 (ec4053_686_1_531 g ec4053_686_1_81 ec4053_686_1_136 (nat_lit 2125) (ec4053_686_1_522 g (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec4053_686_1_671 g))) (ec4053_686_1_530 g ec4053_686_1_379 ec4053_686_1_191 (nat_lit 64) (ec4053_686_1_515 g ec4053_686_1_11 ec4053_686_1_379 ec4053_686_1_180 (ec4053_686_1_644 g))) ec4053_686_1_738

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


