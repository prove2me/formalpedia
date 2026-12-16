-- Prove2me | Definitions.hex_a0.hex_1d.Def_OAIQ844VE365
-- name    : OAIQ844VE365
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:05:10.076064+00:00
-- url     : https://prove2.me/theorems/a01d6349-3538-5f0b-9940-2a623d96f328
-- title:
--   Definitions bundle OAIQ844VE365 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 77 declarations of OpenAI's Lean: 77 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE347`, `OAIQ844VE351` and `OAIQ844VE352` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE372`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_b6.hex_b1.Def_OAIQ844VE351
import Definitions.hex_36.hex_63.Def_OAIQ844VE352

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
theorem ec27162_8072_1_3698 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3699 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3896 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3704 H B K θ

omit g in
theorem ec27162_8072_1_3898 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3709 H B K θ

omit g in
theorem ec27162_8072_1_3900 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3707 H B K θ

omit g in
theorem ec27162_8072_1_3902 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3705 H B K θ

omit g in
theorem ec27162_8072_1_3903 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3699 H B K θ

omit g in
theorem ec27162_8072_1_3907 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3706 H B K θ

omit g in
theorem ec27162_8072_1_3909 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3698 H B K θ

omit g in
theorem ec27162_8072_1_3910 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3708 H B K θ

omit g in
theorem ec27162_8072_1_3913 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3710 H B K θ

omit g in
theorem ec27162_8072_1_4157 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3896 H B K θ

omit g in
theorem ec27162_8072_1_4163 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3910 H B K θ

omit g in
theorem ec27162_8072_1_4164 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3909 H B K θ

omit g in
theorem ec27162_8072_1_4166 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3898 H B K θ

omit g in
theorem ec27162_8072_1_4171 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3913 H B K θ

omit g in
theorem ec27162_8072_1_4174 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3900 H B K θ

omit g in
theorem ec27162_8072_1_4176 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3903 H B K θ

omit g in
theorem ec27162_8072_1_4179 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3902 H B K θ

omit g in
theorem ec27162_8072_1_4183 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3907 H B K θ

omit g in
theorem ec27162_8072_1_4575 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4176 H B K θ

omit g in
theorem ec27162_8072_1_4598 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4164 H B K θ

omit g in
theorem ec27162_8072_1_4608 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4157 H B K θ

omit g in
theorem ec27162_8072_1_4609 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4179 H B K θ

omit g in
theorem ec27162_8072_1_4657 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4243 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4883 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4608 H B K θ

omit g in
theorem ec27162_8072_1_4906 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4575 H B K θ

omit g in
theorem ec27162_8072_1_4914 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4598 H B K θ

omit g in
theorem ec27162_8072_1_4958 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4657 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5189 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4906 H B K θ

omit g in
theorem ec27162_8072_1_5206 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4914 H B K θ

omit g in
theorem ec27162_8072_1_5234 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4883 H B K θ

omit g in
theorem ec27162_8072_1_5262 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4958 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5508 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5189 H B K θ

omit g in
theorem ec27162_8072_1_5526 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5234 H B K θ

omit g in
theorem ec27162_8072_1_5530 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5206 H B K θ

omit g in
theorem ec27162_8072_1_5574 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5262 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5819 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5526 H B K θ

omit g in
theorem ec27162_8072_1_5832 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5508 H B K θ

omit g in
theorem ec27162_8072_1_5833 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5530 H B K θ

omit g in
theorem ec27162_8072_1_5878 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5574 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6154 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5819 H B K θ

omit g in
theorem ec27162_8072_1_6158 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5832 H B K θ

omit g in
theorem ec27162_8072_1_6169 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5833 H B K θ

omit g in
theorem ec27162_8072_1_6186 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5878 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6357 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6154 H B K θ

omit g in
theorem ec27162_8072_1_6358 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6158 H B K θ

omit g in
theorem ec27162_8072_1_6368 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6169 H B K θ

omit g in
theorem ec27162_8072_1_6380 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6186 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6543 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6368 H B K θ

omit g in
theorem ec27162_8072_1_6547 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6357 H B K θ

omit g in
theorem ec27162_8072_1_6548 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6358 H B K θ

omit g in
theorem ec27162_8072_1_6570 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6380 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6738 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6548 H B K θ

omit g in
theorem ec27162_8072_1_6748 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6543 H B K θ

omit g in
theorem ec27162_8072_1_6749 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6547 H B K θ

omit g in
theorem ec27162_8072_1_6763 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6570 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6932 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6749 H B K θ

omit g in
theorem ec27162_8072_1_6944 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6748 H B K θ

omit g in
theorem ec27162_8072_1_6946 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6738 H B K θ

omit g in
theorem ec27162_8072_1_6953 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6763 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7123 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6946 H B K θ

omit g in
theorem ec27162_8072_1_7124 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6944 H B K θ

omit g in
theorem ec27162_8072_1_7125 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6932 H B K θ

omit g in
theorem ec27162_8072_1_7147 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6953 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7305 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7125 H B K θ

omit g in
theorem ec27162_8072_1_7318 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7124 H B K θ

omit g in
theorem ec27162_8072_1_7321 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7123 H B K θ

omit g in
theorem ec27162_8072_1_7335 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7147 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7498 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7318 H B K θ

omit g in
theorem ec27162_8072_1_7511 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7305 H B K θ

omit g in
theorem ec27162_8072_1_7518 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7321 H B K θ

omit g in
theorem ec27162_8072_1_7527 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7335 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7694 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7498 H B K θ

omit g in
theorem ec27162_8072_1_7695 :
    ∀ (H B K : Real) (θ : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7518 H B K θ

omit g in
theorem ec27162_8072_1_7700 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1180 (ec27162_8072_1_3691 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7511 H B K θ

omit g in
theorem ec27162_8072_1_7706 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7527 A D κ H c B K g

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


