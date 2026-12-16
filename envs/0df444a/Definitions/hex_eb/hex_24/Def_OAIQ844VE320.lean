-- Prove2me | Definitions.hex_eb.hex_24.Def_OAIQ844VE320
-- name    : OAIQ844VE320
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:28:17.573106+00:00
-- url     : https://prove2.me/theorems/eb241162-8e2a-5606-950e-b4284bc86fa8
-- title:
--   Definitions bundle OAIQ844VE320 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 119 declarations of OpenAI's Lean: 2 definitions and 117 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_871`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_590`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE303`, `OAIQ844VE304`, `OAIQ844VE308` and `OAIQ844VE309` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE339`, `OAIQ844VE340`, `OAIQ844VE341` and `OAIQ844VE342`.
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
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_76.hex_d2.Def_OAIQ844VE301
import Definitions.hex_15.hex_9b.Def_OAIQ844VE303
import Definitions.hex_19.hex_3f.Def_OAIQ844VE304
import Definitions.hex_a5.hex_3f.Def_OAIQ844VE308
import Definitions.hex_8c.hex_d1.Def_OAIQ844VE309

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
@[reducible] noncomputable def ec27162_8072_1_871 :
    Nat :=
  ec27162_8072_1_592 ec27162_8072_1_13

omit g in
theorem ec27162_8072_1_1971 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1955 H K)

omit g in
theorem ec27162_8072_1_2057 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)

omit g in
theorem ec27162_8072_1_2080 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2052 H K)

omit g in
theorem ec27162_8072_1_2251 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2241 H B)

omit g in
theorem ec27162_8072_1_2252 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2241 H B)

omit g in
theorem ec27162_8072_1_2268 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)

omit g in
theorem ec27162_8072_1_2272 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)

omit g in
theorem ec27162_8072_1_2273 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)

omit g in
theorem ec27162_8072_1_2352 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)

omit g in
theorem ec27162_8072_1_2354 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)

omit g in
theorem ec27162_8072_1_2364 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2355 H K)

omit g in
theorem ec27162_8072_1_2709 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_304 ec27162_8072_1_1794 :=
  fun (H K : Real) ↦ ec27162_8072_1_2268 H K ec27162_8072_1_304 (ec27162_8072_1_928 H K) ec27162_8072_1_1794 (ec27162_8072_1_2273 H K)

omit g in
theorem ec27162_8072_1_2798 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_2268 H K ec27162_8072_1_209 ec27162_8072_1_1179 ec27162_8072_1_1235 (ec27162_8072_1_2709 H K)

omit g in
theorem ec27162_8072_1_3466 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_2251 H B

omit g in
theorem ec27162_8072_1_3475 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_2798 H K

omit g in
theorem ec27162_8072_1_3487 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2080 H K

omit g in
theorem ec27162_8072_1_3566 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_1971 H K

omit g in
theorem ec27162_8072_1_3576 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2364 H K

omit g in
theorem ec27162_8072_1_3607 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_2252 H B

omit g in
theorem ec27162_8072_1_3731 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3566 H K

omit g in
theorem ec27162_8072_1_3754 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_3475 H K

omit g in
theorem ec27162_8072_1_3793 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_3607 H B

omit g in
theorem ec27162_8072_1_3820 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_3466 H B

omit g in
theorem ec27162_8072_1_3874 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3487 H K

omit g in
theorem ec27162_8072_1_4013 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_3754 H K

omit g in
theorem ec27162_8072_1_4055 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_3793 H B

omit g in
theorem ec27162_8072_1_4057 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_3820 H B

omit g in
theorem ec27162_8072_1_4111 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3874 H K

omit g in
theorem ec27162_8072_1_4121 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3731 H K

omit g in
theorem ec27162_8072_1_4373 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_4013 H K

omit g in
theorem ec27162_8072_1_4386 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4111 H K

omit g in
theorem ec27162_8072_1_4434 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4055 H B

omit g in
theorem ec27162_8072_1_4464 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_4057 H B

omit g in
theorem ec27162_8072_1_4484 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4121 H K

omit g in
theorem ec27162_8072_1_4724 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_4464 H B

omit g in
theorem ec27162_8072_1_4776 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4484 H K

omit g in
theorem ec27162_8072_1_4781 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4386 H K

omit g in
theorem ec27162_8072_1_4782 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_4373 H K

omit g in
theorem ec27162_8072_1_4851 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4434 H B

omit g in
theorem ec27162_8072_1_5028 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_4724 H B

omit g in
theorem ec27162_8072_1_5115 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_4851 H B

omit g in
theorem ec27162_8072_1_5164 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4781 H K

omit g in
theorem ec27162_8072_1_5165 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_4782 H K

omit g in
theorem ec27162_8072_1_5173 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4776 H K

omit g in
theorem ec27162_8072_1_5332 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5173 H K

omit g in
theorem ec27162_8072_1_5357 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5164 H K

omit g in
theorem ec27162_8072_1_5367 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5115 H B

omit g in
theorem ec27162_8072_1_5371 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_5165 H K

omit g in
theorem ec27162_8072_1_5396 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_5028 H B

omit g in
theorem ec27162_8072_1_5635 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5332 H K

omit g in
theorem ec27162_8072_1_5718 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5367 H B

omit g in
theorem ec27162_8072_1_5727 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_5371 H K

omit g in
theorem ec27162_8072_1_5757 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_5396 H B

omit g in
theorem ec27162_8072_1_5785 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5357 H K

omit g in
theorem ec27162_8072_1_5999 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_5727 H K

omit g in
theorem ec27162_8072_1_6026 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_5718 H B

omit g in
theorem ec27162_8072_1_6073 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5785 H K

omit g in
theorem ec27162_8072_1_6095 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5635 H K

omit g in
theorem ec27162_8072_1_6107 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_5757 H B

omit g in
theorem ec27162_8072_1_6208 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6095 H K

omit g in
theorem ec27162_8072_1_6236 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_5999 H K

omit g in
theorem ec27162_8072_1_6269 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6026 H B

omit g in
theorem ec27162_8072_1_6317 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6073 H K

omit g in
theorem ec27162_8072_1_6337 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_6107 H B

omit g in
theorem ec27162_8072_1_6389 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6208 H K

omit g in
theorem ec27162_8072_1_6391 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_6337 H B

omit g in
theorem ec27162_8072_1_6455 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6269 H B

omit g in
theorem ec27162_8072_1_6481 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_6236 H K

omit g in
theorem ec27162_8072_1_6517 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6317 H K

omit g in
theorem ec27162_8072_1_6604 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6389 H K

omit g in
theorem ec27162_8072_1_6621 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6517 H K

omit g in
theorem ec27162_8072_1_6626 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_6481 H K

omit g in
theorem ec27162_8072_1_6637 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_6391 H B

omit g in
theorem ec27162_8072_1_6677 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6455 H B

omit g in
theorem ec27162_8072_1_6785 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6604 H K

omit g in
theorem ec27162_8072_1_6790 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_6626 H K

omit g in
theorem ec27162_8072_1_6846 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6677 H B

omit g in
theorem ec27162_8072_1_6868 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6647 H K

omit g in
theorem ec27162_8072_1_6888 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6621 H K

omit g in
theorem ec27162_8072_1_6911 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_6637 H B

omit g in
theorem ec27162_8072_1_7006 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_6846 H B

omit g in
theorem ec27162_8072_1_7029 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6868 H K

omit g in
theorem ec27162_8072_1_7038 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6785 H K

omit g in
theorem ec27162_8072_1_7040 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_6911 H B

omit g in
theorem ec27162_8072_1_7061 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_6790 H K

omit g in
theorem ec27162_8072_1_7106 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6888 H K

omit g in
theorem ec27162_8072_1_7251 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7038 H K

omit g in
theorem ec27162_8072_1_7258 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7106 H K

omit g in
theorem ec27162_8072_1_7263 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_7040 H B

omit g in
theorem ec27162_8072_1_7269 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7029 H K

omit g in
theorem ec27162_8072_1_7287 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_7061 H K

omit g in
theorem ec27162_8072_1_7295 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7006 H B

omit g in
theorem ec27162_8072_1_7406 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_7287 H K

omit g in
theorem ec27162_8072_1_7412 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7258 H K

omit g in
theorem ec27162_8072_1_7422 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7269 H K

omit g in
theorem ec27162_8072_1_7433 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7295 H B

omit g in
theorem ec27162_8072_1_7440 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_7263 H B

omit g in
theorem ec27162_8072_1_7472 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7251 H K

omit g in
theorem ec27162_8072_1_7544 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7412 H K

omit g in
theorem ec27162_8072_1_7546 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1955 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7472 H K

omit g in
theorem ec27162_8072_1_7552 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_7440 H B

omit g in
theorem ec27162_8072_1_7554 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) ec27162_8072_1_209 ec27162_8072_1_1235 :=
  fun (H K : Real) ↦ ec27162_8072_1_7406 H K

omit g in
theorem ec27162_8072_1_7561 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2241 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_7433 H B

omit g in
theorem ec27162_8072_1_7562 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7422 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

theorem ec24948_4418_1_1491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1490 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_4418_1_1519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) ec24948_4418_1_42 (ec24948_4418_1_433 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1365 g T a ec24948_4418_1_42 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_433 g T) (ec24948_4418_1_1498 g T a)

theorem ec24948_4418_1_1611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_893 ec24948_4418_1_1153) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1577 g T ((ec24948_4418_1_163 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec24948_4418_1_163 g T).1 (ec24948_4418_1_801 T hT) (ec24948_4418_1_1491 g)))

theorem ec24948_4418_1_1629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1263 Bool.false (nat_lit 1638399) (ec24948_4418_1_1611 g T hT)

theorem ec24948_4418_1_1701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_785 ec24948_4418_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1697 g T (ec24948_4418_1_1044 g)

theorem ec24948_4418_1_1706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1102) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1102 Bool.false (nat_lit 1638399) (ec24948_4418_1_1701 g T)

theorem ec24948_4418_1_1771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1113 ec24948_4418_1_813) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1768 g T (ec24948_4418_1_1334 g T hT)

theorem ec24948_4418_1_1782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1244) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1244 Bool.false (nat_lit 1638399) (ec24948_4418_1_1771 g T hT)

theorem ec24948_4418_1_1789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1248 ec24948_4418_1_1265) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1248 ec24948_4418_1_1265 Bool.false Bool.false (ec24948_4418_1_1782 g T hT)

theorem ec24948_4418_1_1943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1248 ec24948_4418_1_1265) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1789 g T hT (ec24948_4418_1_1629 g T hT)

theorem ec24948_4418_1_2222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec24948_4418_1_786 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_122 (ec24948_4418_1_786 g) (ec24948_4418_1_672 g) (ec24948_4418_1_1528 g) (ec24948_4418_1_2220 g)

theorem ec24948_4418_1_2231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1012 ec24948_4418_1_1213) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2165 g T a (ec24948_4418_1_2222 g)

theorem ec24948_4418_1_2232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1301) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1301 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2231 g T a)

@[reducible] noncomputable def ec24948_5651_1_590 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


