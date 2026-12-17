-- Prove2me | Definitions.hex_fa.hex_45.Def_OAIQ844VE462
-- name    : OAIQ844VE462
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:09:22.97993+00:00
-- url     : https://prove2.me/theorems/fa457208-0c3c-558d-9fd4-105e1f39a2bf
-- title:
--   Definitions bundle OAIQ844VE462 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 95 declarations of OpenAI's Lean: 37 definitions and 58 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_349`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_364`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_400`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_401`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_402`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_419`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_423`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_442`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_463`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_473`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_479`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_492`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_499`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_599`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_639`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_656`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_661`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_676`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_685`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_698`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_707`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_712`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_713`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_716`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_734`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_745`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_807`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_827`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_849`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_929`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_350`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE452` and `OAIQ844VE453` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE471`, `OAIQ844VE472` and `OAIQ844VE473`.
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
import Definitions.hex_8a.hex_99.Def_OAIQ844VE452
import Definitions.hex_15.hex_d9.Def_OAIQ844VE453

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

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_339 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_15

omit g in
@[reducible] noncomputable def ec27162_10641_1_349 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_62

omit g in
@[reducible] noncomputable def ec27162_10641_1_364 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_117

omit g in
@[reducible] noncomputable def ec27162_10641_1_400 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_10641_1_364

omit g in
@[reducible] noncomputable def ec27162_10641_1_401 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_170

omit g in
@[reducible] noncomputable def ec27162_10641_1_402 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_170

omit g in
@[reducible] noncomputable def ec27162_10641_1_419 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_231

omit g in
@[reducible] noncomputable def ec27162_10641_1_423 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_231

omit g in
@[reducible] noncomputable def ec27162_10641_1_425 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_35

omit g in
@[reducible] noncomputable def ec27162_10641_1_442 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_247

omit g in
@[reducible] noncomputable def ec27162_10641_1_444 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_428

omit g in
@[reducible] noncomputable def ec27162_10641_1_463 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_428

omit g in
@[reducible] noncomputable def ec27162_10641_1_473 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_103

omit g in
@[reducible] noncomputable def ec27162_10641_1_479 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767749971491839)) ec27162_10641_1_463

omit g in
@[reducible] noncomputable def ec27162_10641_1_492 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_473

omit g in
@[reducible] noncomputable def ec27162_10641_1_499 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_157

omit g in
@[reducible] noncomputable def ec27162_10641_1_565 :
    Nat :=
  Nat.add ec27162_10641_1_335 ec27162_10641_1_349

omit g in
@[reducible] noncomputable def ec27162_10641_1_599 :
    Nat :=
  ec27162_10641_1_33 ec27162_10641_1_565

omit g in
@[reducible] noncomputable def ec27162_10641_1_639 :
    Nat :=
  Nat.add ec27162_10641_1_401 ec27162_10641_1_400

omit g in
@[reducible] noncomputable def ec27162_10641_1_656 :
    Nat :=
  Nat.add ec27162_10641_1_419 ec27162_10641_1_419

omit g in
@[reducible] noncomputable def ec27162_10641_1_661 :
    Nat :=
  Nat.add ec27162_10641_1_423 ec27162_10641_1_442

omit g in
@[reducible] noncomputable def ec27162_10641_1_676 :
    Nat :=
  ec27162_10641_1_37 ec27162_10641_1_661

omit g in
@[reducible] noncomputable def ec27162_10641_1_685 :
    Nat :=
  Nat.add ec27162_10641_1_492 ec27162_10641_1_444

omit g in
@[reducible] noncomputable def ec27162_10641_1_698 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767)) ec27162_10641_1_685

omit g in
@[reducible] noncomputable def ec27162_10641_1_707 :
    Nat :=
  Nat.add ec27162_10641_1_499 ec27162_10641_1_513

omit g in
@[reducible] noncomputable def ec27162_10641_1_712 :
    Nat :=
  Nat.add ec27162_10641_1_339 ec27162_10641_1_639

omit g in
@[reducible] noncomputable def ec27162_10641_1_713 :
    Nat :=
  ec27162_10641_1_23 ec27162_10641_1_707

omit g in
@[reducible] noncomputable def ec27162_10641_1_716 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_712

omit g in
@[reducible] noncomputable def ec27162_10641_1_734 :
    Nat :=
  Nat.add ec27162_10641_1_402 ec27162_10641_1_656

omit g in
@[reducible] noncomputable def ec27162_10641_1_745 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_734

omit g in
@[reducible] noncomputable def ec27162_10641_1_807 :
    Nat :=
  Nat.add ec27162_10641_1_713 ec27162_10641_1_479

omit g in
@[reducible] noncomputable def ec27162_10641_1_827 :
    Nat :=
  Nat.add ec27162_10641_1_599 ec27162_10641_1_716

omit g in
@[reducible] noncomputable def ec27162_10641_1_849 :
    Nat :=
  Nat.add ec27162_10641_1_676 ec27162_10641_1_745

omit g in
theorem ec27162_10641_1_884 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) d t :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)

omit g in
theorem ec27162_10641_1_885 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_282 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)

omit g in
theorem ec27162_10641_1_886 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_929 :
    Nat :=
  Nat.add ec27162_10641_1_849 ec27162_10641_1_827

omit g in
theorem ec27162_10641_1_939 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_360 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)

omit g in
theorem ec27162_10641_1_940 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)

omit g in
theorem ec27162_10641_1_943 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_363 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)

omit g in
theorem ec27162_10641_1_944 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) d t :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)

omit g in
theorem ec27162_10641_1_945 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_363 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)

omit g in
theorem ec27162_10641_1_946 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_360 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)

omit g in
theorem ec27162_10641_1_947 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) d t :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)

omit g in
theorem ec27162_10641_1_949 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_950 :
    ∀ (B K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_951 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_952 :
    ∀ (B K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_953 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_954 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_955 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_956 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_957 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_958 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_959 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_960 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) (Nat.add k l) Bool.true :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_961 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add k l) Bool.true :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_962 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_963 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_941 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_941 B K J)

omit g in
theorem ec27162_10641_1_965 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_942 B K J)

omit g in
theorem ec27162_10641_1_975 :
    ∀ (B K J : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) ec27162_10641_1_81 ec27162_10641_1_431 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_941 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_10641_1_81) (Nat.mul n ec27162_10641_1_431) :=
  fun (B K J : Real) ↦ ec27162_10641_1_955 B K J ec27162_10641_1_81 ec27162_10641_1_431

omit g in
theorem ec27162_10641_1_976 :
    ∀ (B K J : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) ec27162_10641_1_81 ec27162_10641_1_428 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_942 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_10641_1_81) (Nat.mul n ec27162_10641_1_428) :=
  fun (B K J : Real) ↦ ec27162_10641_1_959 B K J ec27162_10641_1_81 ec27162_10641_1_428

omit g in
theorem ec27162_10641_1_990 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_998 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_1021 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_247 (ec27162_10641_1_870 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_247 (ec27162_10641_1_149 B J) (ec27162_10641_1_870 B K J) (ec27162_10641_1_887 B K J)

omit g in
theorem ec27162_10641_1_1027 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_351 (ec27162_10641_1_926 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_351 (ec27162_10641_1_38 K) (ec27162_10641_1_926 B K J) (ec27162_10641_1_940 B K J)

omit g in
theorem ec27162_10641_1_1028 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_231 (ec27162_10641_1_851 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_231 (ec27162_10641_1_234 B J) (ec27162_10641_1_851 B K J) (ec27162_10641_1_1021 B K J)

omit g in
theorem ec27162_10641_1_1033 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_347 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 (Nat.add ec27162_10641_1_238 ec27162_10641_1_346) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_347 (nat_lit 0) (ec27162_10641_1_88 ec27162_10641_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_10641_1_604) (ec27162_10641_1_600 ec27162_10641_1_5 ec27162_10641_1_347 ec27162_10641_1_226 ec27162_10641_1_597) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_10641_1_604 ec27162_10641_1_238 ec27162_10641_1_346 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_10641_1_604 ec27162_10641_1_161 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_10641_1_604 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 (nat_lit 0) ec27162_10641_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_10641_1_604) (ec27162_10641_1_598 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec27162_10641_1_834) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_10641_1_81) ec27162_10641_1_370 ec27162_10641_1_153 ec27162_10641_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_604 ec27162_10641_1_81 ec27162_10641_1_96 (nat_lit 69) (ec27162_10641_1_600 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec27162_10641_1_834)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_10641_1_604 ec27162_10641_1_347 ec27162_10641_1_145 (nat_lit 100) (ec27162_10641_1_598 ec27162_10641_1_5 ec27162_10641_1_347 ec27162_10641_1_226 ec27162_10641_1_597)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

omit g in
theorem ec27162_10641_1_1034 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_170 (ec27162_10641_1_809 K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_170 (ec27162_10641_1_460 B J) (ec27162_10641_1_809 K J) (ec27162_10641_1_1028 B K J)

omit g in
theorem ec27162_10641_1_1038 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_328 (ec27162_10641_1_908 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_328 (ec27162_10641_1_42 B) (ec27162_10641_1_908 B K J) (ec27162_10641_1_1027 B K J)

omit g in
theorem ec27162_10641_1_1048 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_117 (ec27162_10641_1_725 K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_117 ec27162_10641_1_347 (ec27162_10641_1_725 K J) (ec27162_10641_1_1034 B K J)

omit g in
theorem ec27162_10641_1_1049 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 ec27162_10641_1_62) :=
  fun (B K J : Real) ↦ ec27162_10641_1_886 B K J ec27162_10641_1_62 (ec27162_10641_1_407 K J) (ec27162_10641_1_620 K J) (ec27162_10641_1_1048 B K J)

omit g in
theorem ec27162_10641_1_1050 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_62 (ec27162_10641_1_620 K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_62 (ec27162_10641_1_407 K J) (ec27162_10641_1_620 K J) (ec27162_10641_1_1048 B K J)

omit g in
theorem ec27162_10641_1_1051 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_313 (ec27162_10641_1_883 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_313 (ec27162_10641_1_7 J) (ec27162_10641_1_883 B K J) (ec27162_10641_1_1038 B K J)

omit g in
theorem ec27162_10641_1_1053 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_15 ec27162_10641_1_212 :=
  fun (B K J : Real) ↦ ec27162_10641_1_884 B K J ec27162_10641_1_15 (ec27162_10641_1_461 K J) ec27162_10641_1_212 (ec27162_10641_1_1050 B K J)

omit g in
theorem ec27162_10641_1_1055 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) ec27162_10641_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 (nat_lit 1)) :=
  fun (B K J : Real) ↦ ec27162_10641_1_886 B K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910326400)) (ec27162_10641_1_1053 B K J)

omit g in
theorem ec27162_10641_1_1058 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_285 (ec27162_10641_1_866 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_285 (ec27162_10641_1_344 K) (ec27162_10641_1_866 B K J) (ec27162_10641_1_1051 B K J)

omit g in
theorem ec27162_10641_1_1060 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_261 (ec27162_10641_1_841 B J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_261 (ec27162_10641_1_436 K J) (ec27162_10641_1_841 B J) (ec27162_10641_1_1058 B K J)

omit g in
theorem ec27162_10641_1_1063 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_224 (ec27162_10641_1_817 B J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_224 B (ec27162_10641_1_817 B J) (ec27162_10641_1_1060 B K J)

omit g in
theorem ec27162_10641_1_1064 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_363 ec27162_10641_1_224) :=
  fun (B K J : Real) ↦ ec27162_10641_1_945 B K J ec27162_10641_1_224 B (ec27162_10641_1_817 B J) (ec27162_10641_1_1060 B K J)

omit g in
theorem ec27162_10641_1_1067 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_157 (ec27162_10641_1_700 B J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_157 ec27162_10641_1_522 (ec27162_10641_1_700 B J) (ec27162_10641_1_1063 B K J)

omit g in
theorem ec27162_10641_1_1071 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_103 (ec27162_10641_1_532 B J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_103 ec27162_10641_1_347 (ec27162_10641_1_532 B J) (ec27162_10641_1_1067 B K J)

omit g in
theorem ec27162_10641_1_1075 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_73 (ec27162_10641_1_340 B) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_73 (ec27162_10641_1_218 B J) (ec27162_10641_1_340 B) (ec27162_10641_1_1071 B K J)

omit g in
theorem ec27162_10641_1_1079 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) ec27162_10641_1_35 (ec27162_10641_1_127 B) :=
  fun (B K J : Real) ↦ ec27162_10641_1_944 B K J ec27162_10641_1_35 ec27162_10641_1_81 (ec27162_10641_1_127 B) (ec27162_10641_1_1075 B K J)

omit g in
theorem ec27162_10641_1_1081 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)) ec27162_10641_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_363 ec27162_10641_1_35) :=
  fun (B K J : Real) ↦ ec27162_10641_1_945 B K J ec27162_10641_1_35 ec27162_10641_1_81 (ec27162_10641_1_127 B) (ec27162_10641_1_1075 B K J)

omit g in
theorem ec27162_10641_1_1100 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add ec27162_10641_1_613 ec27162_10641_1_607) (Bool.or Bool.true Bool.false) :=
  fun (B K J : Real) ↦ ec27162_10641_1_889 B K J ec27162_10641_1_613 ec27162_10641_1_607 Bool.true Bool.false (ec27162_10641_1_891 B K J ec27162_10641_1_370 ec27162_10641_1_130 ec27162_10641_1_404 ec27162_10641_1_341 (ec27162_10641_1_890 B K J ec27162_10641_1_347 ec27162_10641_1_362 (nat_lit 100) (ec27162_10641_1_885 B K J ec27162_10641_1_117 ec27162_10641_1_347 (ec27162_10641_1_725 K J) (ec27162_10641_1_1034 B K J))) (ec27162_10641_1_894 B K J ec27162_10641_1_81 ec27162_10641_1_310 (nat_lit 70) (ec27162_10641_1_1055 B K J)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec27162_10641_1_893 B K J ec27162_10641_1_564 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_888 B K J) (ec27162_10641_1_407 K J) (ec27162_10641_1_461 K J) ec27162_10641_1_352 ec27162_10641_1_331 (ec27162_10641_1_885 B K J ec27162_10641_1_62 (ec27162_10641_1_407 K J) (ec27162_10641_1_620 K J) (ec27162_10641_1_1048 B K J)) (ec27162_10641_1_886 B K J ec27162_10641_1_15 (ec27162_10641_1_461 K J) ec27162_10641_1_212 (ec27162_10641_1_1050 B K J)) (ec27162_10641_1_435 K J)))

omit g in
theorem ec27162_10641_1_1139 :
    ∀ (B K J : Real), @Eq.{1} Real (ec27162_10641_1_218 B J) (ec27162_10641_1_111 B J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_440 ec27162_10641_1_699) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_10641_1_942 B K J) (ec27162_10641_1_218 B J) (ec27162_10641_1_111 B J) ec27162_10641_1_440 ec27162_10641_1_699 (ec27162_10641_1_943 B K J ec27162_10641_1_73 (ec27162_10641_1_218 B J) (ec27162_10641_1_340 B) (ec27162_10641_1_1071 B K J)) (ec27162_10641_1_958 B K J (ec27162_10641_1_12 B) (ec27162_10641_1_7 J) ec27162_10641_1_388 ec27162_10641_1_571 (ec27162_10641_1_945 B K J (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131071000098303900)) (ec27162_10641_1_1079 B K J)) (ec27162_10641_1_945 B K J ec27162_10641_1_313 (ec27162_10641_1_7 J) (ec27162_10641_1_883 B K J) (ec27162_10641_1_1038 B K J)))

omit g in
theorem ec27162_10641_1_1142 :
    ∀ (B K J : Real), @LE.le.{0} Real Real.instLE (ec27162_10641_1_436 K J) (ec27162_10641_1_239 B J ec27162_10641_1_369) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_534 ec27162_10641_1_683) Bool.false :=
  fun (B K J : Real) ↦ ec27162_10641_1_965 B K J (ec27162_10641_1_436 K J) (ec27162_10641_1_239 B J ec27162_10641_1_369) ec27162_10641_1_534 ec27162_10641_1_683 (ec27162_10641_1_943 B K J ec27162_10641_1_261 (ec27162_10641_1_436 K J) (ec27162_10641_1_841 B J) (ec27162_10641_1_1058 B K J)) (ec27162_10641_1_958 B K J (ec27162_10641_1_218 B J) ec27162_10641_1_369 ec27162_10641_1_441 ec27162_10641_1_488 (ec27162_10641_1_945 B K J ec27162_10641_1_73 (ec27162_10641_1_218 B J) (ec27162_10641_1_340 B) (ec27162_10641_1_1071 B K J)) (ec27162_10641_1_959 B K J ec27162_10641_1_347 ec27162_10641_1_472 (nat_lit 2) (ec27162_10641_1_945 B K J ec27162_10641_1_103 ec27162_10641_1_347 (ec27162_10641_1_532 B J) (ec27162_10641_1_1067 B K J))))

omit g in
theorem ec27162_10641_1_1149 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add ec27162_10641_1_356 ec27162_10641_1_759) (Bool.or Bool.true Bool.true) :=
  fun (B K J : Real) ↦ ec27162_10641_1_889 B K J ec27162_10641_1_356 ec27162_10641_1_759 Bool.true Bool.true (ec27162_10641_1_893 B K J ec27162_10641_1_343 Bool.true (nat_lit 922337203685477580729) (ec27162_10641_1_891 B K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 (nat_lit 0) ec27162_10641_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_10641_1_888 B K J)) (ec27162_10641_1_1055 B K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27162_10641_1_1100 B K J)

omit g in
theorem ec27162_10641_1_1153 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) ec27162_10641_1_929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add ec27162_10641_1_814 ec27162_10641_1_929) (Bool.or Bool.true Bool.true) :=
  fun (B K J : Real) ↦ ec27162_10641_1_889 B K J ec27162_10641_1_814 ec27162_10641_1_929 Bool.true Bool.true (ec27162_10641_1_1149 B K J)

omit g in
theorem ec27162_10641_1_1159 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_713 ec27162_10641_1_479) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_713 ec27162_10641_1_479 Bool.false Bool.true (ec27162_10641_1_951 B K J ec27162_10641_1_707 Bool.false (nat_lit 3276774) (ec27162_10641_1_965 B K J ec27162_10641_1_522 B ec27162_10641_1_499 ec27162_10641_1_513 (ec27162_10641_1_943 B K J ec27162_10641_1_157 ec27162_10641_1_522 (ec27162_10641_1_700 B J) (ec27162_10641_1_1063 B K J)) (ec27162_10641_1_1064 B K J) (ec27162_10641_1_76 H B K h))) (ec27162_10641_1_951 B K J ec27162_10641_1_463 Bool.true (nat_lit 32767749971491839) (ec27162_10641_1_961 B K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 (nat_lit 0) ec27162_10641_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_10641_1_942 B K J)) (ec27162_10641_1_1081 B K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec27162_10641_1_1165 :
    ∀ (B K J : Real), @LT.lt.{0} Real Real.instLT (ec27162_10641_1_71 B) (ec27162_10641_1_186 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_418 ec27162_10641_1_692) Bool.true :=
  fun (B K J : Real) ↦ ec27162_10641_1_961 B K J (ec27162_10641_1_71 B) (ec27162_10641_1_186 B) ec27162_10641_1_418 ec27162_10641_1_692 (ec27162_10641_1_954 B K J (ec27162_10641_1_12 B) ec27162_10641_1_405 (nat_lit 65536) (ec27162_10641_1_943 B K J (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131071000098303900)) (ec27162_10641_1_1079 B K J))) (ec27162_10641_1_958 B K J B ec27162_10641_1_135 ec27162_10641_1_513 ec27162_10641_1_439 (ec27162_10641_1_1064 B K J) (ec27162_10641_1_976 B K J (nat_lit 1048576) (ec27162_10641_1_1081 B K J)))

omit g in
@[reducible] noncomputable def ec27162_10641_1_1283 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_117) :=
  fun (K J : Real) ↦ ec27162_10641_1_809 K J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1293 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_231) :=
  fun (B K J : Real) ↦ ec27162_10641_1_870 B K J

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_350 :
    Nat :=
  Nat.add ec27420_2864_1_227 ec27420_2864_1_193

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


