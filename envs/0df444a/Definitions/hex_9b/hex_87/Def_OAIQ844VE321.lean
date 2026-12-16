-- Prove2me | Definitions.hex_9b.hex_87.Def_OAIQ844VE321
-- name    : OAIQ844VE321
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:28:57.169391+00:00
-- url     : https://prove2.me/theorems/9b87a427-2035-5b5b-9398-37d987bb59eb
-- title:
--   Definitions bundle OAIQ844VE321 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 114 declarations of OpenAI's Lean: 18 definitions and 96 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1084`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_699`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_712`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_719`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_751`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_759`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_770`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_814`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_825`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_845`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_858`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_905`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_959`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_966`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE303` and `OAIQ844VE304` of this split.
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
theorem ec27162_8072_1_2062 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)

omit g in
theorem ec27162_8072_1_2074 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2052 H K)

omit g in
theorem ec27162_8072_1_2079 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2052 H K)

omit g in
theorem ec27162_8072_1_2239 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)

omit g in
theorem ec27162_8072_1_2266 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)

omit g in
theorem ec27162_8072_1_2269 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)

omit g in
theorem ec27162_8072_1_2278 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2265 H K)

omit g in
theorem ec27162_8072_1_2287 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2264 H K)

omit g in
theorem ec27162_8072_1_2349 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)

omit g in
theorem ec27162_8072_1_2370 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2355 H K)

omit g in
theorem ec27162_8072_1_3510 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_2370 H K

omit g in
theorem ec27162_8072_1_3533 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2052 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_2079 H K

omit g in
theorem ec27162_8072_1_3538 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2287 H K

omit g in
theorem ec27162_8072_1_3614 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2278 H K

omit g in
theorem ec27162_8072_1_3626 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2074 H K

omit g in
theorem ec27162_8072_1_3738 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3626 H K

omit g in
theorem ec27162_8072_1_3749 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3614 H K

omit g in
theorem ec27162_8072_1_3759 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_3510 H K

omit g in
theorem ec27162_8072_1_3787 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3473 H K

omit g in
theorem ec27162_8072_1_3848 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3538 H K

omit g in
theorem ec27162_8072_1_3997 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_3759 H K

omit g in
theorem ec27162_8072_1_4071 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3738 H K

omit g in
theorem ec27162_8072_1_4081 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3787 H K

omit g in
theorem ec27162_8072_1_4083 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3848 H K

omit g in
theorem ec27162_8072_1_4090 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3749 H K

omit g in
theorem ec27162_8072_1_4379 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4083 H K

omit g in
theorem ec27162_8072_1_4405 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_3997 H K

omit g in
theorem ec27162_8072_1_4491 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4081 H K

omit g in
theorem ec27162_8072_1_4525 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4090 H K

omit g in
theorem ec27162_8072_1_4532 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4071 H K

omit g in
theorem ec27162_8072_1_4708 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4525 H K

omit g in
theorem ec27162_8072_1_4721 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4491 H K

omit g in
theorem ec27162_8072_1_4773 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_4405 H K

omit g in
theorem ec27162_8072_1_4789 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4532 H K

omit g in
theorem ec27162_8072_1_4864 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4379 H K

omit g in
theorem ec27162_8072_1_4995 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4789 H K

omit g in
theorem ec27162_8072_1_5059 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4721 H K

omit g in
theorem ec27162_8072_1_5078 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4708 H K

omit g in
theorem ec27162_8072_1_5104 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4864 H K

omit g in
theorem ec27162_8072_1_5107 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_4773 H K

omit g in
theorem ec27162_8072_1_5311 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5078 H K

omit g in
theorem ec27162_8072_1_5323 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5107 H K

omit g in
theorem ec27162_8072_1_5418 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5104 H K

omit g in
theorem ec27162_8072_1_5430 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4995 H K

omit g in
theorem ec27162_8072_1_5448 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5059 H K

omit g in
theorem ec27162_8072_1_5607 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5323 H K

omit g in
theorem ec27162_8072_1_5664 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5448 H K

omit g in
theorem ec27162_8072_1_5689 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5311 H K

omit g in
theorem ec27162_8072_1_5695 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5418 H K

omit g in
theorem ec27162_8072_1_5708 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5430 H K

omit g in
theorem ec27162_8072_1_6006 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5689 H K

omit g in
theorem ec27162_8072_1_6012 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5664 H K

omit g in
theorem ec27162_8072_1_6016 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5695 H K

omit g in
theorem ec27162_8072_1_6025 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5708 H K

omit g in
theorem ec27162_8072_1_6029 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_5607 H K

omit g in
theorem ec27162_8072_1_6195 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6012 H K

omit g in
theorem ec27162_8072_1_6222 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6029 H K

omit g in
theorem ec27162_8072_1_6253 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6016 H K

omit g in
theorem ec27162_8072_1_6255 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6006 H K

omit g in
theorem ec27162_8072_1_6312 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6025 H K

omit g in
theorem ec27162_8072_1_6405 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6253 H K

omit g in
theorem ec27162_8072_1_6410 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6255 H K

omit g in
theorem ec27162_8072_1_6421 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6195 H K

omit g in
theorem ec27162_8072_1_6467 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6222 H K

omit g in
theorem ec27162_8072_1_6533 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6312 H K

omit g in
theorem ec27162_8072_1_6580 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6467 H K

omit g in
theorem ec27162_8072_1_6603 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6421 H K

omit g in
theorem ec27162_8072_1_6605 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6533 H K

omit g in
theorem ec27162_8072_1_6657 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6405 H K

omit g in
theorem ec27162_8072_1_6658 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6410 H K

omit g in
theorem ec27162_8072_1_6777 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6657 H K

omit g in
theorem ec27162_8072_1_6810 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6603 H K

omit g in
theorem ec27162_8072_1_6859 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6580 H K

omit g in
theorem ec27162_8072_1_6874 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6605 H K

omit g in
theorem ec27162_8072_1_6904 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6658 H K

omit g in
theorem ec27162_8072_1_6987 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6904 H K

omit g in
theorem ec27162_8072_1_7045 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6777 H K

omit g in
theorem ec27162_8072_1_7093 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6810 H K

omit g in
theorem ec27162_8072_1_7097 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6874 H K

omit g in
theorem ec27162_8072_1_7100 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_6859 H K

omit g in
theorem ec27162_8072_1_7189 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7045 H K

omit g in
theorem ec27162_8072_1_7215 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7100 H K

omit g in
theorem ec27162_8072_1_7226 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7093 H K

omit g in
theorem ec27162_8072_1_7231 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6987 H K

omit g in
theorem ec27162_8072_1_7285 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7097 H K

omit g in
theorem ec27162_8072_1_7362 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7226 H K

omit g in
theorem ec27162_8072_1_7366 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7285 H K

omit g in
theorem ec27162_8072_1_7455 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7231 H K

omit g in
theorem ec27162_8072_1_7475 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7215 H K

omit g in
theorem ec27162_8072_1_7485 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7189 H K

omit g in
theorem ec27162_8072_1_7566 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7362 H K

omit g in
theorem ec27162_8072_1_7568 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2355 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7475 H K

omit g in
theorem ec27162_8072_1_7577 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2264 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7485 H K

omit g in
theorem ec27162_8072_1_7579 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2052 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7366 H K

omit g in
theorem ec27162_8072_1_7580 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7455 H K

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

@[reducible] noncomputable def ec24948_4418_1_699 :
    Nat :=
  ec24948_4418_1_686 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_712 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_4418_1_699

@[reducible] noncomputable def ec24948_4418_1_719 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_699

@[reducible] noncomputable def ec24948_4418_1_751 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65339391999998951423)) ec24948_4418_1_719

@[reducible] noncomputable def ec24948_4418_1_759 :
    Nat :=
  ec24948_4418_1_686 ec24948_4418_1_142

@[reducible] noncomputable def ec24948_4418_1_770 :
    Nat :=
  ec24948_4418_1_687 ec24948_4418_1_224

@[reducible] noncomputable def ec24948_4418_1_814 :
    Nat :=
  ec24948_4418_1_686 ec24948_4418_1_401

@[reducible] noncomputable def ec24948_4418_1_825 :
    Nat :=
  ec24948_4418_1_687 ec24948_4418_1_401

@[reducible] noncomputable def ec24948_4418_1_845 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_4418_1_825

@[reducible] noncomputable def ec24948_4418_1_858 :
    Nat :=
  ec24948_4418_1_686 ec24948_4418_1_449

@[reducible] noncomputable def ec24948_4418_1_905 :
    Nat :=
  ec24948_4418_1_687 ec24948_4418_1_517

@[reducible] noncomputable def ec24948_4418_1_959 :
    Nat :=
  ec24948_4418_1_687 ec24948_4418_1_584

@[reducible] noncomputable def ec24948_4418_1_966 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_4418_1_959

@[reducible] noncomputable def ec24948_4418_1_1084 :
    Nat :=
  Nat.add ec24948_4418_1_876 ec24948_4418_1_712

@[reducible] noncomputable def ec24948_4418_1_1135 :
    Nat :=
  Nat.add ec24948_4418_1_905 ec24948_4418_1_814

@[reducible] noncomputable def ec24948_4418_1_1145 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1135

@[reducible] noncomputable def ec24948_4418_1_1169 :
    Nat :=
  Nat.add ec24948_4418_1_966 ec24948_4418_1_858

@[reducible] noncomputable def ec24948_4418_1_1231 :
    Nat :=
  Nat.add ec24948_4418_1_845 ec24948_4418_1_1084

theorem ec24948_4418_1_1901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) → ∀ (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real Real.instLE (@Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (@Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)))) fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T z a b c)) (Real.exp (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@Nat.cast.{0} Real Real.instNatCast T)) (ec24948_4418_1_786 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hz : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec24948_4418_1_1900 g T hT z hz a b

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


