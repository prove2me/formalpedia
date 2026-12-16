-- Prove2me | Definitions.hex_14.hex_3e.Def_OAIQ844VE364
-- name    : OAIQ844VE364
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:07:40.605479+00:00
-- url     : https://prove2.me/theorems/143e5939-4b38-5617-b558-f7d7059cba8c
-- title:
--   Definitions bundle OAIQ844VE364 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 91 declarations of OpenAI's Lean: 7 definitions and 84 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_304`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_317`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_337`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_340`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_378`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE347`, `OAIQ844VE351` and `OAIQ844VE352` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE368`, `OAIQ844VE370` and `OAIQ844VE372`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_b6.hex_b1.Def_OAIQ844VE351
import Definitions.hex_36.hex_63.Def_OAIQ844VE352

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
theorem ec27162_8072_1_3696 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)

omit g in
theorem ec27162_8072_1_3697 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)

omit g in
theorem ec27162_8072_1_3700 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3701 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3702 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3703 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_3695 H B K θ)

omit g in
theorem ec27162_8072_1_3714 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3696 H B K θ ec27162_8072_1_52 ec27162_8072_1_276 (ec27162_8072_1_3589 H B) (ec27162_8072_1_3712 H B K θ)

omit g in
theorem ec27162_8072_1_3715 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3696 H B K θ (nat_lit 1) (ec27162_8072_1_3543 H B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 562949953421314000000003600)) (ec27162_8072_1_3713 H B K θ)

omit g in
theorem ec27162_8072_1_3752 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3558 H K

omit g in
theorem ec27162_8072_1_3899 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3715 H B K θ

omit g in
theorem ec27162_8072_1_3901 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3703 H B K θ

omit g in
theorem ec27162_8072_1_3905 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3697 H B K θ

omit g in
theorem ec27162_8072_1_3906 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3696 H B K θ

omit g in
theorem ec27162_8072_1_3912 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3700 H B K θ

omit g in
theorem ec27162_8072_1_3914 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3711 H B K θ

omit g in
theorem ec27162_8072_1_3915 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3701 H B K θ

omit g in
theorem ec27162_8072_1_3918 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3694 H B K θ

omit g in
theorem ec27162_8072_1_3919 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3714 H B K θ

omit g in
theorem ec27162_8072_1_4044 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3752 H K

omit g in
theorem ec27162_8072_1_4159 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3905 H B K θ

omit g in
theorem ec27162_8072_1_4160 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3918 H B K θ

omit g in
theorem ec27162_8072_1_4165 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3906 H B K θ

omit g in
theorem ec27162_8072_1_4167 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3901 H B K θ

omit g in
theorem ec27162_8072_1_4168 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3912 H B K θ

omit g in
theorem ec27162_8072_1_4169 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3914 H B K θ

omit g in
theorem ec27162_8072_1_4172 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3919 H B K θ

omit g in
theorem ec27162_8072_1_4177 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3899 H B K θ

omit g in
theorem ec27162_8072_1_4178 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3915 H B K θ

omit g in
theorem ec27162_8072_1_4576 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4168 H B K θ

omit g in
theorem ec27162_8072_1_4583 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4160 H B K θ

omit g in
theorem ec27162_8072_1_4585 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4167 H B K θ

omit g in
theorem ec27162_8072_1_4593 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4178 H B K θ

omit g in
theorem ec27162_8072_1_4884 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4576 H B K θ

omit g in
theorem ec27162_8072_1_4902 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4593 H B K θ

omit g in
theorem ec27162_8072_1_4913 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4583 H B K θ

omit g in
theorem ec27162_8072_1_4922 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4585 H B K θ

omit g in
theorem ec27162_8072_1_5213 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4922 H B K θ

omit g in
theorem ec27162_8072_1_5215 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4902 H B K θ

omit g in
theorem ec27162_8072_1_5220 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4913 H B K θ

omit g in
theorem ec27162_8072_1_5231 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4884 H B K θ

omit g in
theorem ec27162_8072_1_5505 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5215 H B K θ

omit g in
theorem ec27162_8072_1_5512 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5220 H B K θ

omit g in
theorem ec27162_8072_1_5515 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5213 H B K θ

omit g in
theorem ec27162_8072_1_5527 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5231 H B K θ

omit g in
theorem ec27162_8072_1_5798 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5515 H B K θ

omit g in
theorem ec27162_8072_1_5808 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5505 H B K θ

omit g in
theorem ec27162_8072_1_5823 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5527 H B K θ

omit g in
theorem ec27162_8072_1_5835 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5512 H B K θ

omit g in
theorem ec27162_8072_1_6155 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5798 H B K θ

omit g in
theorem ec27162_8072_1_6160 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5808 H B K θ

omit g in
theorem ec27162_8072_1_6165 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5823 H B K θ

omit g in
theorem ec27162_8072_1_6168 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5835 H B K θ

omit g in
theorem ec27162_8072_1_6348 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6160 H B K θ

omit g in
theorem ec27162_8072_1_6349 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6155 H B K θ

omit g in
theorem ec27162_8072_1_6356 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6168 H B K θ

omit g in
theorem ec27162_8072_1_6359 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6165 H B K θ

omit g in
theorem ec27162_8072_1_6541 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6349 H B K θ

omit g in
theorem ec27162_8072_1_6551 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6356 H B K θ

omit g in
theorem ec27162_8072_1_6553 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6359 H B K θ

omit g in
theorem ec27162_8072_1_6559 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6348 H B K θ

omit g in
theorem ec27162_8072_1_6741 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6541 H B K θ

omit g in
theorem ec27162_8072_1_6743 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6553 H B K θ

omit g in
theorem ec27162_8072_1_6745 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6551 H B K θ

omit g in
theorem ec27162_8072_1_6756 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6559 H B K θ

omit g in
theorem ec27162_8072_1_6927 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6743 H B K θ

omit g in
theorem ec27162_8072_1_6935 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6741 H B K θ

omit g in
theorem ec27162_8072_1_6938 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6756 H B K θ

omit g in
theorem ec27162_8072_1_6939 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6745 H B K θ

omit g in
theorem ec27162_8072_1_7127 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6927 H B K θ

omit g in
theorem ec27162_8072_1_7129 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6935 H B K θ

omit g in
theorem ec27162_8072_1_7133 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6938 H B K θ

omit g in
theorem ec27162_8072_1_7135 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6939 H B K θ

omit g in
theorem ec27162_8072_1_7307 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7135 H B K θ

omit g in
theorem ec27162_8072_1_7308 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7129 H B K θ

omit g in
theorem ec27162_8072_1_7325 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7133 H B K θ

omit g in
theorem ec27162_8072_1_7326 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7127 H B K θ

omit g in
theorem ec27162_8072_1_7500 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7308 H B K θ

omit g in
theorem ec27162_8072_1_7501 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7325 H B K θ

omit g in
theorem ec27162_8072_1_7504 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7326 H B K θ

omit g in
theorem ec27162_8072_1_7515 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7307 H B K θ

omit g in
theorem ec27162_8072_1_7679 :
    ∀ (H B K : Real) (θ : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7500 H B K θ

omit g in
theorem ec27162_8072_1_7680 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.true :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7504 H B K θ

omit g in
theorem ec27162_8072_1_7682 :
    ∀ (H B K : Real) (θ : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_3695 H B K θ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) Bool.false :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7501 H B K θ

omit g in
theorem ec27162_8072_1_7688 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7515 H B K θ

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1547_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_68 (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)

@[reducible] noncomputable def ec74239_1547_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_304 P)

@[reducible] noncomputable def ec74239_1547_1_337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_4 (ec74239_1547_1_250 P) ec74239_1547_1_171

@[reducible] noncomputable def ec74239_1547_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) ec74239_1547_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) ec74239_1547_1_22 (ec74239_1547_1_253 P) ec74239_1547_1_141

@[reducible] noncomputable def ec74239_1547_1_367 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec74239_1547_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec74239_1547_1_78 ec74239_1547_1_31 ec74239_1547_1_296

@[reducible] noncomputable def ec74239_1547_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec74239_1547_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec74239_1547_1_38 ec74239_1547_1_341

@[reducible] noncomputable def ec74239_1547_1_378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_337 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


