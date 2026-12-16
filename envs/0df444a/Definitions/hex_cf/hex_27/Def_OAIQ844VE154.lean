-- Prove2me | Definitions.hex_cf.hex_27.Def_OAIQ844VE154
-- name    : OAIQ844VE154
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:47:38.858274+00:00
-- url     : https://prove2.me/theorems/cf273047-7310-5fc8-8b14-0d67673bf683
-- title:
--   Definitions bundle OAIQ844VE154 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 240 declarations of OpenAI's Lean: 126 definitions and 114 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_245`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_267`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_281`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_287`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_351` and 86 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE134`, `OAIQ844VE135`, `OAIQ844VE136` and `OAIQ844VE137` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE173`, `OAIQ844VE174`, `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE177`, `OAIQ844VE178` and `OAIQ844VE179`.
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
import Definitions.hex_f8.hex_f1.Def_OAIQ844VE134
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE135
import Definitions.hex_b4.hex_89.Def_OAIQ844VE136
import Definitions.hex_1a.hex_7f.Def_OAIQ844VE137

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

section

def u (i : M S) : Vars' S := some (.inr (.inl i))
def v (i j : M S) : Vars' S := some (.inr (.inr (.inl (i, j))))
def w (i j : M S) : Vars' S := some (.inr (.inr (.inr (i, j))))

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1321 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 ec27162_4222_1_68 ec27162_4222_1_891 :=
  ec27162_4222_1_1040 ec27162_4222_1_68 ec27162_4222_1_58 ec27162_4222_1_891 ec27162_4222_1_1041

omit g in
theorem ec27162_4222_1_1357 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_130 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_850 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012)) (ec27162_4222_1_1312 A)

omit g in
theorem ec27162_4222_1_1417 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) d t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)

omit g in
theorem ec27162_4222_1_1421 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)

omit g in
theorem ec27162_4222_1_1424 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_521 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)

omit g in
theorem ec27162_4222_1_1432 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1436 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1454 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_138 (ec27162_4222_1_825 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1272 A D κ H c B S ec27162_4222_1_138 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_825 B) (ec27162_4222_1_1273 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1461 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_215 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_1060 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec27162_4222_1_1449 A)

omit g in
theorem ec27162_4222_1_1462 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_1126 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1126 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_4222_1_1116 A D κ H c S)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1101 A D κ H c S))

omit g in
theorem ec27162_4222_1_1476 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1477 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_476 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1478 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1479 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_476 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1481 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1482 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1483 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1484 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1486 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1487 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1490 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_87 (ec27162_4222_1_454 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1272 A D κ H c B S ec27162_4222_1_87 ec27162_4222_1_475 (ec27162_4222_1_454 B) (ec27162_4222_1_1454 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1502 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_19 ec27162_4222_1_269 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1272 A D κ H c B S ec27162_4222_1_19 (ec27162_4222_1_30 B) ec27162_4222_1_269 (ec27162_4222_1_1490 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1521 :
    @LT.lt.{0} Real Real.instLT ec27162_4222_1_500 ec27162_4222_1_175 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 (Nat.add ec27162_4222_1_293 ec27162_4222_1_211) ec27162_4222_1_500 ec27162_4222_1_175 (Nat.mul (nat_lit 10) ec27162_4222_1_219) (Nat.mul (nat_lit 7) ec27162_4222_1_143) (ec27162_4222_1_810 ec27162_4222_1_475 ec27162_4222_1_219 (nat_lit 10) (ec27162_4222_1_796 ec27162_4222_1_48 ec27162_4222_1_475 ec27162_4222_1_268 ec27162_4222_1_794)) (ec27162_4222_1_813 ec27162_4222_1_102 ec27162_4222_1_143 (nat_lit 7) (ec27162_4222_1_802 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_4222_1_1218)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_793 ec27162_4222_1_505 ec27162_4222_1_166 ec27162_4222_1_293 ec27162_4222_1_211 (ec27162_4222_1_813 ec27162_4222_1_475 ec27162_4222_1_201 (nat_lit 100) (ec27162_4222_1_802 ec27162_4222_1_48 ec27162_4222_1_475 ec27162_4222_1_268 ec27162_4222_1_794)) (ec27162_4222_1_810 ec27162_4222_1_102 ec27162_4222_1_153 (nat_lit 70) (ec27162_4222_1_796 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_4222_1_1218)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit g in
theorem ec27162_4222_1_1524 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_499 (ec27162_4222_1_1398 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_499 (ec27162_4222_1_409 A) (ec27162_4222_1_1398 A D κ H c S) (ec27162_4222_1_1421 A D κ H c S)

omit g in
theorem ec27162_4222_1_1555 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_473 (ec27162_4222_1_1385 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_473 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1385 A D κ H c S) (ec27162_4222_1_1524 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1556 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1574 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_450 (ec27162_4222_1_1465 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_450 (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_1465 A D κ H c B S) (ec27162_4222_1_1476 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1587 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_436 (ec27162_4222_1_1460 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_436 (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_1460 A D κ H c B S) (ec27162_4222_1_1574 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1588 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (ec27162_4222_1_836 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_476 ec27162_4222_1_436) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_436 (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_1460 A D κ H c B S) (ec27162_4222_1_1574 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1595 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_408 (ec27162_4222_1_1444 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_408 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1444 A D κ H c B S) (ec27162_4222_1_1587 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1603 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_378 (ec27162_4222_1_1415 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_378 ec27162_4222_1_475 (ec27162_4222_1_1415 A D κ H c B S) (ec27162_4222_1_1595 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1610 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_300 (ec27162_4222_1_1127 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_300 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_1127 A D κ H c B S) (ec27162_4222_1_1603 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1615 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_4222_1_11 A) ec27162_4222_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_4222_1_11 A) ec27162_4222_1_179) (ec27162_4222_1_77 A) ec27162_4222_1_628 (ec27162_4222_1_94 (nat_lit 64) (ec27162_4222_1_11 A) ec27162_4222_1_102 (ec27162_4222_1_54 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) (Nat.add ec27162_4222_1_889 ec27162_4222_1_870) ec27162_4222_1_628 (ec27162_4222_1_77 A) (Nat.add ec27162_4222_1_382 ec27162_4222_1_423) (ec27162_4222_1_263 ec27162_4222_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_1062 A) ec27162_4222_1_164 ec27162_4222_1_512 ec27162_4222_1_382 ec27162_4222_1_423 (ec27162_4222_1_1060 A ec27162_4222_1_7 ec27162_4222_1_164 ec27162_4222_1_297 (ec27162_4222_1_1402 A)) (ec27162_4222_1_1077 A ec27162_4222_1_475 ec27162_4222_1_410 (nat_lit 64) (ec27162_4222_1_1060 A ec27162_4222_1_92 ec27162_4222_1_475 ec27162_4222_1_516 (ec27162_4222_1_1324 A)))) (ec27162_4222_1_1059 A ec27162_4222_1_137 (ec27162_4222_1_77 A) ec27162_4222_1_879 (ec27162_4222_1_1057 A)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1071 A ec27162_4222_1_889 ec27162_4222_1_870 Bool.true Bool.true (ec27162_4222_1_1071 A ec27162_4222_1_439 ec27162_4222_1_651 Bool.false Bool.true (ec27162_4222_1_1069 A ec27162_4222_1_407 Bool.false (nat_lit 9) (ec27162_4222_1_1076 A ec27162_4222_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_357 (nat_lit 0) (ec27162_4222_1_1059 A ec27162_4222_1_7 ec27162_4222_1_164 ec27162_4222_1_297 (ec27162_4222_1_1402 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_4222_1_1062 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec27162_4222_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec27162_4222_1_1069 A ec27162_4222_1_620 Bool.true (nat_lit 63) (ec27162_4222_1_1074 A ec27162_4222_1_500 ec27162_4222_1_175 ec27162_4222_1_426 ec27162_4222_1_384 (ec27162_4222_1_1072 A ec27162_4222_1_475 ec27162_4222_1_392 (nat_lit 10) (ec27162_4222_1_1059 A ec27162_4222_1_92 ec27162_4222_1_475 ec27162_4222_1_516 (ec27162_4222_1_1324 A))) (ec27162_4222_1_1077 A ec27162_4222_1_102 ec27162_4222_1_325 (nat_lit 7) (ec27162_4222_1_1461 A)) ec27162_4222_1_1521))) (ec27162_4222_1_1071 A ec27162_4222_1_655 ec27162_4222_1_417 Bool.false Bool.true (ec27162_4222_1_1069 A ec27162_4222_1_624 Bool.false (nat_lit 9) (ec27162_4222_1_1076 A ec27162_4222_1_193 (ec27162_4222_1_77 A) ec27162_4222_1_345 ec27162_4222_1_433 (ec27162_4222_1_1072 A ec27162_4222_1_102 ec27162_4222_1_318 (nat_lit 10000000000) (ec27162_4222_1_1059 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec27162_4222_1_1449 A))) (ec27162_4222_1_1060 A ec27162_4222_1_137 (ec27162_4222_1_77 A) ec27162_4222_1_879 (ec27162_4222_1_1057 A)) (ec27162_4222_1_221 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_77 A) (ec27162_4222_1_1300 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_4222_1_77 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_53 A))))) (ec27162_4222_1_1069 A ec27162_4222_1_347 Bool.true (nat_lit 99999999551) (ec27162_4222_1_1074 A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1062 A)) (ec27162_4222_1_1461 A) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

omit g in
theorem ec27162_4222_1_1616 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_111 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_234 (ec27162_4222_1_11 A) (ec27162_4222_1_111 A) (ec27162_4222_1_1615 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) (ec27162_4222_1_62 A))

omit g in
theorem ec27162_4222_1_1620 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_222 (ec27162_4222_1_1089 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_222 (ec27162_4222_1_11 A) (ec27162_4222_1_1089 A D κ H c B S) (ec27162_4222_1_1610 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1638 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) ec27162_4222_1_878 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.add ec27162_4222_1_598 ec27162_4222_1_878) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1279 A D κ H c B S ec27162_4222_1_598 ec27162_4222_1_878 Bool.true Bool.false (ec27162_4222_1_1278 A D κ H c B S ec27162_4222_1_549 Bool.true (nat_lit 9) (ec27162_4222_1_1276 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_30 B) ec27162_4222_1_353 ec27162_4222_1_377 (ec27162_4222_1_1275 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_302 (nat_lit 18446744073709551616) (ec27162_4222_1_1270 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064840)) (ec27162_4222_1_1502 A D κ H c B S))) (ec27162_4222_1_1271 A D κ H c B S ec27162_4222_1_19 (ec27162_4222_1_30 B) ec27162_4222_1_269 (ec27162_4222_1_1490 A D κ H c B S)) (ec27162_4222_1_234 (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) (ec27162_4222_1_1616 A D κ H c B K g) (ec27162_4222_1_469 A D κ H c B K g))))

omit g in
theorem ec27162_4222_1_1705 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_837 A D κ H c S (ec27162_4222_1_836 A D κ H c S)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_675 ec27162_4222_1_1080) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1483 A D κ H c B S (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_837 A D κ H c S (ec27162_4222_1_836 A D κ H c S)) ec27162_4222_1_675 ec27162_4222_1_1080 (ec27162_4222_1_1479 A D κ H c B S ec27162_4222_1_408 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1444 A D κ H c B S) (ec27162_4222_1_1587 A D κ H c B S)) (ec27162_4222_1_1486 A D κ H c B S (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_836 A D κ H c S) ec27162_4222_1_715 ec27162_4222_1_715 (ec27162_4222_1_1588 A D κ H c B S) (ec27162_4222_1_1588 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1751 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_577 ec27162_4222_1_638) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1484 A D κ H c B S (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_577 ec27162_4222_1_638 (ec27162_4222_1_1479 A D κ H c B S ec27162_4222_1_162 (ec27162_4222_1_30 B) (ec27162_4222_1_1017 A D κ H c S) (ec27162_4222_1_1620 A D κ H c B S)) (ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_300 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_1127 A D κ H c B S) (ec27162_4222_1_1603 A D κ H c B S))

omit g in
@[reducible] noncomputable def ec27162_4222_1_2180 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_995 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2182 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_766 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2185 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_836 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2186 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_444 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2187 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_773 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2190 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_809 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2202 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1208 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2203 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1126 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2206 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1363 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2208 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1136 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2210 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1141 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2211 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_809 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2224 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1269 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2232 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2202 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2233 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2210 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2235 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2211 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2236 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2208 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2239 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2203 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2240 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2206 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_2248 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2224 A D κ H c B S

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
theorem ec48127_4810_1_562 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_409 B K H a) (ec48127_4810_1_308 B K H a)) (ec48127_4810_1_121 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @ec48127_4810_1_2 (ec48127_4810_1_66 (ec48127_4810_1_409 B K H a) (ec48127_4810_1_308 B K H a)) (ec48127_4810_1_395 B K H a) (ec48127_4810_1_121 K) (@mul_le_mul.{0} Real Real.instMul Real.instZero Real.instPreorder (ec48127_4810_1_409 B K H a) (ec48127_4810_1_382 B K H a) (ec48127_4810_1_308 B K H a) (ec48127_4810_1_203 B K) ec48127_4810_1_42 (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@norm_pow_le.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_195 B K H a) (@OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormOneClassMvPolynomial_solutions.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_4810_1_1 Int.instNormOneClass) (ec48127_4810_1_287 B K H a) (ec48127_4810_1_34 B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.norm_code B K H a g (ec48127_4810_1_151 B K H a)) (ec48127_4810_1_320 B K H a (ec48127_4810_1_183 B K H a)) (@pow_nonneg.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) (ec48127_4810_1_367 B K H a) (@IsOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) ec48127_4810_1_42 (ec48127_4810_1_320 B K H a (ec48127_4810_1_287 B K H a)) (ec48127_4810_1_34 B K H a))) (ec48127_4810_1_561 B K H a g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma norm_mult : ‖a.mult‖ ≤ exp (exp^[2] K) := by
  exact (@ec48127_4810_1_2 (ec48127_4810_1_301 B K H a (@HMul.hMul (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@instHMul (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Distrib.toMul (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalNonAssocSemiring.toDistrib (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalRing.toNonUnitalNonAssocRing (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalSeminormedRing.toNonUnitalRing (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_228 B K H a))))))) (ec48127_4810_1_424 B K H a) (ec48127_4810_1_183 B K H a))) (ec48127_4810_1_66 (ec48127_4810_1_301 B K H a (ec48127_4810_1_424 B K H a)) (ec48127_4810_1_301 B K H a (ec48127_4810_1_183 B K H a))) (ec48127_4810_1_121 K) (@norm_mul_le (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_228 B K H a) (ec48127_4810_1_424 B K H a) (ec48127_4810_1_183 B K H a)) (ec48127_4810_1_562 B K H a g))

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_9062_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_106

omit g in
@[reducible] noncomputable def ec48127_9062_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_102

omit g in
@[reducible] noncomputable def ec48127_9062_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_106

omit g in
@[reducible] noncomputable def ec48127_9062_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_102

omit g in
@[reducible] noncomputable def ec48127_9062_1_163 :
    Nat :=
  ec48127_9062_1_136 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_164 :
    Nat :=
  ec48127_9062_1_114 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_165 :
    Nat :=
  ec48127_9062_1_128 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_166 :
    Nat :=
  ec48127_9062_1_124 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_144

omit g in
@[reducible] noncomputable def ec48127_9062_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_144

omit g in
@[reducible] noncomputable def ec48127_9062_1_217 :
    Nat :=
  ec48127_9062_1_136 ec48127_9062_1_26

omit g in
@[reducible] noncomputable def ec48127_9062_1_223 :
    Nat :=
  Nat.mul (nat_lit 2) ec48127_9062_1_164

omit g in
@[reducible] noncomputable def ec48127_9062_1_225 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_166

omit g in
@[reducible] noncomputable def ec48127_9062_1_227 :
    Nat :=
  ec48127_9062_1_179 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_228 :
    Nat :=
  ec48127_9062_1_128 ec48127_9062_1_11

omit g in
@[reducible] noncomputable def ec48127_9062_1_229 :
    Nat :=
  ec48127_9062_1_124 ec48127_9062_1_26

omit g in
@[reducible] noncomputable def ec48127_9062_1_231 :
    Nat :=
  ec48127_9062_1_175 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_245 :
    Nat :=
  ec48127_9062_1_175 ec48127_9062_1_32

omit g in
@[reducible] noncomputable def ec48127_9062_1_246 :
    Nat :=
  ec48127_9062_1_179 ec48127_9062_1_32

omit g in
@[reducible] noncomputable def ec48127_9062_1_259 :
    Nat :=
  ec48127_9062_1_128 ec48127_9062_1_63

omit g in
@[reducible] noncomputable def ec48127_9062_1_267 :
    Nat :=
  ec48127_9062_1_114 ec48127_9062_1_63

omit g in
@[reducible] noncomputable def ec48127_9062_1_280 :
    Nat :=
  ec48127_9062_1_124 ec48127_9062_1_64

omit g in
@[reducible] noncomputable def ec48127_9062_1_281 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_229

omit g in
@[reducible] noncomputable def ec48127_9062_1_284 :
    Nat :=
  ec48127_9062_1_175 ec48127_9062_1_43

omit g in
@[reducible] noncomputable def ec48127_9062_1_287 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_245

omit g in
@[reducible] noncomputable def ec48127_9062_1_299 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_246

omit g in
@[reducible] noncomputable def ec48127_9062_1_308 :
    Nat :=
  ec48127_9062_1_179 ec48127_9062_1_43

omit g in
@[reducible] noncomputable def ec48127_9062_1_320 :
    Nat :=
  ec48127_9062_1_175 ec48127_9062_1_101

omit g in
@[reducible] noncomputable def ec48127_9062_1_324 :
    Nat :=
  ec48127_9062_1_179 ec48127_9062_1_101

omit g in
@[reducible] noncomputable def ec48127_9062_1_331 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 254)) ec48127_9062_1_299

omit g in
@[reducible] noncomputable def ec48127_9062_1_348 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_338

omit g in
@[reducible] noncomputable def ec48127_9062_1_351 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_338

omit g in
@[reducible] noncomputable def ec48127_9062_1_357 :
    Nat :=
  Nat.add ec48127_9062_1_217 ec48127_9062_1_163

omit g in
@[reducible] noncomputable def ec48127_9062_1_362 :
    Nat :=
  ec48127_9062_1_348 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_363 :
    Nat :=
  ec48127_9062_1_351 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_364 :
    Nat :=
  Nat.add ec48127_9062_1_228 ec48127_9062_1_165

omit g in
@[reducible] noncomputable def ec48127_9062_1_371 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_35

omit g in
@[reducible] noncomputable def ec48127_9062_1_378 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_35

omit g in
@[reducible] noncomputable def ec48127_9062_1_383 :
    Nat :=
  Nat.add ec48127_9062_1_231 ec48127_9062_1_246

omit g in
@[reducible] noncomputable def ec48127_9062_1_384 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_47

omit g in
@[reducible] noncomputable def ec48127_9062_1_386 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_9062_1_378

omit g in
@[reducible] noncomputable def ec48127_9062_1_388 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_9062_1_371

omit g in
@[reducible] noncomputable def ec48127_9062_1_389 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_371

omit g in
@[reducible] noncomputable def ec48127_9062_1_390 :
    Nat :=
  Nat.add ec48127_9062_1_223 ec48127_9062_1_259

omit g in
@[reducible] noncomputable def ec48127_9062_1_391 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_9062_1_371

omit g in
@[reducible] noncomputable def ec48127_9062_1_392 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_47

omit g in
@[reducible] noncomputable def ec48127_9062_1_401 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_104

omit g in
@[reducible] noncomputable def ec48127_9062_1_402 :
    Nat :=
  Nat.add ec48127_9062_1_284 ec48127_9062_1_227

omit g in
@[reducible] noncomputable def ec48127_9062_1_417 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_104

omit g in
@[reducible] noncomputable def ec48127_9062_1_422 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7737007186371554976953794559)) ec48127_9062_1_389

omit g in
@[reducible] noncomputable def ec48127_9062_1_428 :
    Nat :=
  Nat.mul (nat_lit 8) ec48127_9062_1_417

omit g in
@[reducible] noncomputable def ec48127_9062_1_429 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_401

omit g in
@[reducible] noncomputable def ec48127_9062_1_431 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_151

omit g in
@[reducible] noncomputable def ec48127_9062_1_436 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_151

omit g in
@[reducible] noncomputable def ec48127_9062_1_448 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_188

omit g in
@[reducible] noncomputable def ec48127_9062_1_451 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_188

omit g in
@[reducible] noncomputable def ec48127_9062_1_465 :
    Nat :=
  Nat.add ec48127_9062_1_320 ec48127_9062_1_308

omit g in
@[reducible] noncomputable def ec48127_9062_1_466 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_274

omit g in
@[reducible] noncomputable def ec48127_9062_1_472 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_448

omit g in
@[reducible] noncomputable def ec48127_9062_1_473 :
    Nat :=
  Nat.add ec48127_9062_1_287 ec48127_9062_1_324

omit g in
@[reducible] noncomputable def ec48127_9062_1_479 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_274

omit g in
@[reducible] noncomputable def ec48127_9062_1_484 :
    Nat :=
  Nat.add ec48127_9062_1_267 ec48127_9062_1_364

omit g in
@[reducible] noncomputable def ec48127_9062_1_487 :
    Nat :=
  ec48127_9062_1_351 ec48127_9062_1_297

omit g in
@[reducible] noncomputable def ec48127_9062_1_488 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_9062_1_466

omit g in
@[reducible] noncomputable def ec48127_9062_1_490 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_297

omit g in
@[reducible] noncomputable def ec48127_9062_1_491 :
    Nat :=
  Nat.add ec48127_9062_1_357 ec48127_9062_1_280

omit g in
@[reducible] noncomputable def ec48127_9062_1_506 :
    Nat :=
  ec48127_9062_1_348 ec48127_9062_1_325

omit g in
@[reducible] noncomputable def ec48127_9062_1_546 :
    Nat :=
  Nat.add ec48127_9062_1_331 ec48127_9062_1_383

omit g in
@[reducible] noncomputable def ec48127_9062_1_565 :
    Nat :=
  Nat.add ec48127_9062_1_225 ec48127_9062_1_491

omit g in
@[reducible] noncomputable def ec48127_9062_1_566 :
    Nat :=
  Nat.add ec48127_9062_1_363 ec48127_9062_1_384

omit g in
@[reducible] noncomputable def ec48127_9062_1_574 :
    Nat :=
  Nat.add ec48127_9062_1_431 ec48127_9062_1_362

omit g in
@[reducible] noncomputable def ec48127_9062_1_587 :
    Nat :=
  ec48127_9062_1_20 ec48127_9062_1_574

omit g in
@[reducible] noncomputable def ec48127_9062_1_588 :
    Nat :=
  Nat.add ec48127_9062_1_429 ec48127_9062_1_388

omit g in
@[reducible] noncomputable def ec48127_9062_1_595 :
    Nat :=
  Nat.add ec48127_9062_1_436 ec48127_9062_1_391

omit g in
@[reducible] noncomputable def ec48127_9062_1_612 :
    Nat :=
  Nat.add ec48127_9062_1_386 ec48127_9062_1_451

omit g in
@[reducible] noncomputable def ec48127_9062_1_625 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec48127_9062_1_588

omit g in
@[reducible] noncomputable def ec48127_9062_1_637 :
    Nat :=
  Nat.add ec48127_9062_1_479 ec48127_9062_1_392

omit g in
@[reducible] noncomputable def ec48127_9062_1_638 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 419423999)) ec48127_9062_1_612

omit g in
@[reducible] noncomputable def ec48127_9062_1_640 :
    Nat :=
  Nat.add ec48127_9062_1_473 ec48127_9062_1_402

omit g in
@[reducible] noncomputable def ec48127_9062_1_643 :
    Nat :=
  Nat.add ec48127_9062_1_472 ec48127_9062_1_436

omit g in
@[reducible] noncomputable def ec48127_9062_1_649 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638374)) ec48127_9062_1_643

omit g in
@[reducible] noncomputable def ec48127_9062_1_683 :
    Nat :=
  Nat.add ec48127_9062_1_566 ec48127_9062_1_506

omit g in
@[reducible] noncomputable def ec48127_9062_1_687 :
    Nat :=
  Nat.add ec48127_9062_1_422 ec48127_9062_1_625

omit g in
@[reducible] noncomputable def ec48127_9062_1_692 :
    Nat :=
  ec48127_9062_1_20 ec48127_9062_1_683

omit g in
@[reducible] noncomputable def ec48127_9062_1_696 :
    Nat :=
  Nat.add ec48127_9062_1_488 ec48127_9062_1_595

omit g in
@[reducible] noncomputable def ec48127_9062_1_709 :
    Nat :=
  ec48127_9062_1_24 ec48127_9062_1_696

omit g in
@[reducible] noncomputable def ec48127_9062_1_710 :
    Nat :=
  Nat.add ec48127_9062_1_465 ec48127_9062_1_640

omit g in
@[reducible] noncomputable def ec48127_9062_1_711 :
    Nat :=
  Nat.add ec48127_9062_1_487 ec48127_9062_1_637

omit g in
@[reducible] noncomputable def ec48127_9062_1_714 :
    Nat :=
  ec48127_9062_1_20 ec48127_9062_1_711

omit g in
theorem ec48127_9062_1_730 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_106 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)

omit g in
theorem ec48127_9062_1_731 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)

omit g in
theorem ec48127_9062_1_733 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_106 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)

omit g in
theorem ec48127_9062_1_735 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_102 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)

omit g in
theorem ec48127_9062_1_736 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_102 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)

omit g in
theorem ec48127_9062_1_737 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) ec48127_9062_1_106 (ec48127_9062_1_719 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)

omit g in
theorem ec48127_9062_1_738 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)

omit g in
theorem ec48127_9062_1_739 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_102 (ec48127_9062_1_717 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)

omit g in
theorem ec48127_9062_1_741 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_734 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_734 K J)

omit g in
theorem ec48127_9062_1_742 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_734 K J)

omit g in
theorem ec48127_9062_1_750 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_144 (ec48127_9062_1_724 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)

omit g in
theorem ec48127_9062_1_751 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)

omit g in
theorem ec48127_9062_1_752 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_144 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)

omit g in
theorem ec48127_9062_1_754 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_144 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)

omit g in
theorem ec48127_9062_1_755 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_749 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_749 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_749 K J)

omit g in
theorem ec48127_9062_1_757 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_749 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_763 :
    Nat :=
  Nat.add ec48127_9062_1_638 ec48127_9062_1_649

omit g in
@[reducible] noncomputable def ec48127_9062_1_770 :
    Nat :=
  Nat.add ec48127_9062_1_587 ec48127_9062_1_709

omit g in
@[reducible] noncomputable def ec48127_9062_1_785 :
    Nat :=
  Nat.add ec48127_9062_1_692 ec48127_9062_1_714

omit g in
theorem ec48127_9062_1_799 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_338 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)

omit g in
theorem ec48127_9062_1_800 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_338 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)

omit g in
theorem ec48127_9062_1_801 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)

omit g in
theorem ec48127_9062_1_802 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_338 (ec48127_9062_1_784 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)

omit g in
theorem ec48127_9062_1_804 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_805 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_806 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_807 :
    ∀ (K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.mul (Nat.succ n) k) s :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_808 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_810 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_811 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add k l) Bool.true :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_803 K J)

omit g in
theorem ec48127_9062_1_823 :
    ∀ (K J : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) ec48127_9062_1_78 ec48127_9062_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_803 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_9062_1_78) (Nat.mul n ec48127_9062_1_371) :=
  fun (K J : Real) ↦ ec48127_9062_1_806 K J ec48127_9062_1_78 ec48127_9062_1_371

omit g in
@[reducible] noncomputable def ec48127_9062_1_824 :
    Nat :=
  Nat.add ec48127_9062_1_687 ec48127_9062_1_770

omit g in
theorem ec48127_9062_1_843 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_844 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_840 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_852 :
    Nat :=
  Nat.add ec48127_9062_1_785 ec48127_9062_1_763

omit g in
theorem ec48127_9062_1_853 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) ec48127_9062_1_63 (ec48127_9062_1_567 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_738 K J ec48127_9062_1_63 (ec48127_9062_1_556 K J) (ec48127_9062_1_567 K J) (ec48127_9062_1_737 K J)

omit g in
theorem ec48127_9062_1_854 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_64 (ec48127_9062_1_569 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_731 K J ec48127_9062_1_64 (ec48127_9062_1_556 K J) (ec48127_9062_1_569 K J) (ec48127_9062_1_739 K J)

omit g in
theorem ec48127_9062_1_856 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_101 (ec48127_9062_1_684 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_751 K J ec48127_9062_1_101 (ec48127_9062_1_177 K J) (ec48127_9062_1_684 K J) (ec48127_9062_1_750 K J)

omit g in
theorem ec48127_9062_1_868 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_26 (ec48127_9062_1_309 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_731 K J ec48127_9062_1_26 (ec48127_9062_1_413 K J) (ec48127_9062_1_309 K J) (ec48127_9062_1_854 K J)

omit g in
theorem ec48127_9062_1_869 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) ec48127_9062_1_11 (ec48127_9062_1_311 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_738 K J ec48127_9062_1_11 (ec48127_9062_1_413 K J) (ec48127_9062_1_311 K J) (ec48127_9062_1_853 K J)

omit g in
theorem ec48127_9062_1_887 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_43 (ec48127_9062_1_646 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_751 K J ec48127_9062_1_43 (ec48127_9062_1_269 K J) (ec48127_9062_1_646 K J) (ec48127_9062_1_856 K J)

omit g in
theorem ec48127_9062_1_892 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) (ec48127_9062_1_203 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_106 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_730 K J (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_9062_1_869 K J)

omit g in
theorem ec48127_9062_1_893 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_325 (ec48127_9062_1_773 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_325 (ec48127_9062_1_264 K J) (ec48127_9062_1_773 K J) (ec48127_9062_1_802 K J)

omit g in
theorem ec48127_9062_1_895 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) (ec48127_9062_1_399 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_144 ec48127_9062_1_32) :=
  fun (K J : Real) ↦ ec48127_9062_1_754 K J ec48127_9062_1_32 (ec48127_9062_1_399 K J) (ec48127_9062_1_482 K J) (ec48127_9062_1_887 K J)

omit g in
theorem ec48127_9062_1_896 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_32 (ec48127_9062_1_482 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_751 K J ec48127_9062_1_32 (ec48127_9062_1_399 K J) (ec48127_9062_1_482 K J) (ec48127_9062_1_887 K J)

omit g in
theorem ec48127_9062_1_900 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_297 (ec48127_9062_1_761 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_297 (ec48127_9062_1_238 K J) (ec48127_9062_1_761 K J) (ec48127_9062_1_893 K J)

omit g in
theorem ec48127_9062_1_902 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_274 (ec48127_9062_1_726 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_274 (ec48127_9062_1_39 K) (ec48127_9062_1_726 K J) (ec48127_9062_1_900 K J)

omit g in
theorem ec48127_9062_1_906 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_188 (ec48127_9062_1_665 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_188 (ec48127_9062_1_328 K) (ec48127_9062_1_665 K J) (ec48127_9062_1_902 K J)

omit g in
theorem ec48127_9062_1_910 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_151 (ec48127_9062_1_639 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_151 (Real.exp K) (ec48127_9062_1_639 K J) (ec48127_9062_1_906 K J)

omit g in
theorem ec48127_9062_1_911 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)) (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_338 ec48127_9062_1_151) :=
  fun (K J : Real) ↦ ec48127_9062_1_799 K J ec48127_9062_1_151 (Real.exp K) (ec48127_9062_1_639 K J) (ec48127_9062_1_906 K J)

omit g in
theorem ec48127_9062_1_913 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_104 (ec48127_9062_1_457 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_104 ec48127_9062_1_359 (ec48127_9062_1_457 K J) (ec48127_9062_1_910 K J)

omit g in
theorem ec48127_9062_1_914 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_47 (ec48127_9062_1_358 K) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_47 (ec48127_9062_1_34 J) (ec48127_9062_1_358 K) (ec48127_9062_1_913 K J)

omit g in
theorem ec48127_9062_1_917 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) ec48127_9062_1_35 (ec48127_9062_1_181 K) :=
  fun (K J : Real) ↦ ec48127_9062_1_801 K J ec48127_9062_1_35 ec48127_9062_1_78 (ec48127_9062_1_181 K) (ec48127_9062_1_914 K J)

omit g in
theorem ec48127_9062_1_918 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)) ec48127_9062_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_338 ec48127_9062_1_35) :=
  fun (K J : Real) ↦ ec48127_9062_1_799 K J ec48127_9062_1_35 ec48127_9062_1_78 (ec48127_9062_1_181 K) (ec48127_9062_1_914 K J)

omit g in
theorem ec48127_9062_1_1029 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_692 ec48127_9062_1_714) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_808 K J ec48127_9062_1_692 ec48127_9062_1_714 Bool.false Bool.false (ec48127_9062_1_807 K J ec48127_9062_1_683 Bool.false (nat_lit 1638399) (ec48127_9062_1_804 K J (ec48127_9062_1_146 K J) (ec48127_9062_1_264 K J) ec48127_9062_1_566 ec48127_9062_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_9062_1_803 K J) (ec48127_9062_1_53 K) (ec48127_9062_1_34 J) ec48127_9062_1_363 ec48127_9062_1_384 (ec48127_9062_1_800 K J (nat_lit 1) (ec48127_9062_1_53 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30948028745486219909726182400)) (ec48127_9062_1_917 K J)) (ec48127_9062_1_800 K J ec48127_9062_1_47 (ec48127_9062_1_34 J) (ec48127_9062_1_358 K) (ec48127_9062_1_913 K J))) (ec48127_9062_1_799 K J ec48127_9062_1_325 (ec48127_9062_1_264 K J) (ec48127_9062_1_773 K J) (ec48127_9062_1_802 K J)) (ec48127_9062_1_463 K J hJ))) (ec48127_9062_1_807 K J ec48127_9062_1_711 Bool.false (nat_lit 1638399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_803 K J) (ec48127_9062_1_238 K J) (ec48127_9062_1_127 K J) ec48127_9062_1_487 ec48127_9062_1_637 (ec48127_9062_1_800 K J ec48127_9062_1_297 (ec48127_9062_1_238 K J) (ec48127_9062_1_761 K J) (ec48127_9062_1_893 K J)) (ec48127_9062_1_805 K J (ec48127_9062_1_39 K) (ec48127_9062_1_34 J) ec48127_9062_1_479 ec48127_9062_1_392 (ec48127_9062_1_799 K J ec48127_9062_1_274 (ec48127_9062_1_39 K) (ec48127_9062_1_726 K J) (ec48127_9062_1_900 K J)) (ec48127_9062_1_799 K J ec48127_9062_1_47 (ec48127_9062_1_34 J) (ec48127_9062_1_358 K) (ec48127_9062_1_913 K J))) (ec48127_9062_1_439 K J hJ)))

omit g in
theorem ec48127_9062_1_1031 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_587 ec48127_9062_1_709) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_808 K J ec48127_9062_1_587 ec48127_9062_1_709 Bool.false Bool.true (ec48127_9062_1_807 K J ec48127_9062_1_574 Bool.false (nat_lit 1638399) (ec48127_9062_1_804 K J (Real.exp K) (ec48127_9062_1_53 K) ec48127_9062_1_431 ec48127_9062_1_362 (ec48127_9062_1_800 K J ec48127_9062_1_151 (Real.exp K) (ec48127_9062_1_639 K J) (ec48127_9062_1_906 K J)) (ec48127_9062_1_799 K J (nat_lit 1) (ec48127_9062_1_53 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30948028745486219909726182400)) (ec48127_9062_1_917 K J)) (ec48127_9062_1_36 K))) (ec48127_9062_1_807 K J ec48127_9062_1_696 Bool.true (nat_lit 24) (ec48127_9062_1_811 K J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_9062_1_39 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) ec48127_9062_1_121) ec48127_9062_1_488 ec48127_9062_1_595 (ec48127_9062_1_810 K J (ec48127_9062_1_39 K) ec48127_9062_1_466 (nat_lit 65536) (ec48127_9062_1_800 K J ec48127_9062_1_274 (ec48127_9062_1_39 K) (ec48127_9062_1_726 K J) (ec48127_9062_1_900 K J))) (ec48127_9062_1_805 K J (Real.exp K) ec48127_9062_1_121 ec48127_9062_1_436 ec48127_9062_1_391 (ec48127_9062_1_911 K J) (ec48127_9062_1_823 K J (nat_lit 1048576) (ec48127_9062_1_918 K J))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (Real.exp K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1))))

omit g in
theorem ec48127_9062_1_1035 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) ec48127_9062_1_763 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_785 ec48127_9062_1_763) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_808 K J ec48127_9062_1_785 ec48127_9062_1_763 Bool.false Bool.true (ec48127_9062_1_1029 K J hJ)

omit g in
theorem ec48127_9062_1_1071 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_687 ec48127_9062_1_770) (Bool.or Bool.true Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_808 K J ec48127_9062_1_687 ec48127_9062_1_770 Bool.true Bool.true (ec48127_9062_1_808 K J ec48127_9062_1_422 ec48127_9062_1_625 Bool.true Bool.true (ec48127_9062_1_807 K J ec48127_9062_1_389 Bool.true (nat_lit 7737007186371554976953794559) (ec48127_9062_1_811 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 (nat_lit 0) ec48127_9062_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_803 K J)) (ec48127_9062_1_918 K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec48127_9062_1_807 K J ec48127_9062_1_588 Bool.true (nat_lit 131071) (ec48127_9062_1_811 K J ec48127_9062_1_368 ec48127_9062_1_129 ec48127_9062_1_429 ec48127_9062_1_388 (ec48127_9062_1_810 K J ec48127_9062_1_359 ec48127_9062_1_401 (nat_lit 100) (ec48127_9062_1_800 K J ec48127_9062_1_104 ec48127_9062_1_359 (ec48127_9062_1_457 K J) (ec48127_9062_1_910 K J))) (ec48127_9062_1_823 K J (nat_lit 70) (ec48127_9062_1_918 K J)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec48127_9062_1_1031 K J)

omit g in
theorem ec48127_9062_1_1076 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) ec48127_9062_1_852 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_824 ec48127_9062_1_852) (Bool.or Bool.true Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_808 K J ec48127_9062_1_824 ec48127_9062_1_852 Bool.true Bool.true (ec48127_9062_1_1071 K J)

omit g in
theorem ec48127_9062_1_1137 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_32 (ec48127_9062_1_482 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_896 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1140 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_9062_1_11) :=
  fun (K J : Real) ↦ ec48127_9062_1_567 K J

omit g in
theorem ec48127_9062_1_1141 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_144 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_754 K J

omit g in
theorem ec48127_9062_1_1142 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) ec48127_9062_1_63 (ec48127_9062_1_567 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_853 K J

omit g in
theorem ec48127_9062_1_1143 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) (ec48127_9062_1_203 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_106 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_892 K J

omit g in
theorem ec48127_9062_1_1144 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_64 (ec48127_9062_1_569 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_854 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1145 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ ec48127_9062_1_734 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1146 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ ec48127_9062_1_749 K J

omit g in
theorem ec48127_9062_1_1147 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_102 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_736 K J

omit g in
theorem ec48127_9062_1_1149 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_102 (ec48127_9062_1_717 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_739 K J

omit g in
theorem ec48127_9062_1_1150 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_144 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_752 K J

omit g in
theorem ec48127_9062_1_1151 :
    ∀ (K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ n) k) s :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1152 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_9062_1_26) :=
  fun (K J : Real) ↦ ec48127_9062_1_569 K J

omit g in
theorem ec48127_9062_1_1157 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_106 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_730 K J

omit g in
theorem ec48127_9062_1_1158 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) ec48127_9062_1_101 (ec48127_9062_1_684 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_856 K J

omit g in
theorem ec48127_9062_1_1159 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_106 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_733 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1160 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_311 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1162 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_309 K J

omit g in
theorem ec48127_9062_1_1163 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) ec48127_9062_1_106 (ec48127_9062_1_719 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_737 K J

omit g in
theorem ec48127_9062_1_1165 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J

omit g in
theorem ec48127_9062_1_1167 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) ec48127_9062_1_26 (ec48127_9062_1_309 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_868 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1169 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_32) :=
  fun (K J : Real) ↦ ec48127_9062_1_646 K J

omit g in
theorem ec48127_9062_1_1171 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)) (ec48127_9062_1_399 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_144 ec48127_9062_1_32) :=
  fun (K J : Real) ↦ ec48127_9062_1_895 K J

omit g in
theorem ec48127_9062_1_1172 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_734 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K J : Real) ↦ ec48127_9062_1_741 K J

omit g in
theorem ec48127_9062_1_1173 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_749 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_749 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_755 K J

omit g in
theorem ec48127_9062_1_1175 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_734 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ ec48127_9062_1_742 K J

omit g in
theorem ec48127_9062_1_1176 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ ec48127_9062_1_757 K J

omit g in
theorem ec48127_9062_1_1177 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_102 d) :=
  fun (K J : Real) ↦ ec48127_9062_1_735 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1180 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ ec48127_9062_1_740 K J

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


