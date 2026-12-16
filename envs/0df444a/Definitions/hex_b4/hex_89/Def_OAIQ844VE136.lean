-- Prove2me | Definitions.hex_b4.hex_89.Def_OAIQ844VE136
-- name    : OAIQ844VE136
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:34.246478+00:00
-- url     : https://prove2.me/theorems/b489eb60-a724-5a96-a41f-660e043239ae
-- title:
--   Definitions bundle OAIQ844VE136 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 78 declarations of OpenAI's Lean: 9 definitions and 69 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_439`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_620`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_651`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_889`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars'`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.seed`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_91`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE106`, `OAIQ844VE114` and `OAIQ844VE118` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE154`, `OAIQ844VE155`, `OAIQ844VE156` and `OAIQ844VE157`.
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
import Definitions.hex_32.hex_fe.Def_OAIQ844VE106
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114
import Definitions.hex_03.hex_27.Def_OAIQ844VE118

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

abbrev Vars' := Option (Vars S)

def seed (i : S.σ) : Vars' S := some (.inl i)

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
@[reducible] noncomputable def ec27162_4222_1_426 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_4222_1_392

omit g in
@[reducible] noncomputable def ec27162_4222_1_439 :
    Nat :=
  ec27162_4222_1_9 ec27162_4222_1_407

omit g in
@[reducible] noncomputable def ec27162_4222_1_620 :
    Nat :=
  Nat.add ec27162_4222_1_426 ec27162_4222_1_384

omit g in
@[reducible] noncomputable def ec27162_4222_1_651 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec27162_4222_1_620

omit g in
theorem ec27162_4222_1_842 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)

omit g in
theorem ec27162_4222_1_844 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_136 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)

omit g in
theorem ec27162_4222_1_849 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)

omit g in
theorem ec27162_4222_1_850 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_130 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)

omit g in
theorem ec27162_4222_1_852 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_130 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)

omit g in
theorem ec27162_4222_1_862 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_136 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)

omit g in
theorem ec27162_4222_1_887 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) d t :=
  fun (A : Real) ↦ ec27162_4222_1_205 (ec27162_4222_1_798 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_889 :
    Nat :=
  Nat.add ec27162_4222_1_439 ec27162_4222_1_651

omit g in
theorem ec27162_4222_1_943 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 ec27162_4222_1_91 ec27162_4222_1_876 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876

omit g in
theorem ec27162_4222_1_944 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876

omit g in
theorem ec27162_4222_1_949 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876

omit g in
theorem ec27162_4222_1_1021 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) ec27162_4222_1_150 (ec27162_4222_1_973 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)

omit g in
theorem ec27162_4222_1_1022 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_150 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)

omit g in
theorem ec27162_4222_1_1023 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)

omit g in
theorem ec27162_4222_1_1025 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_150 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)

omit g in
theorem ec27162_4222_1_1027 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) d t :=
  fun (A : Real) ↦ ec27162_4222_1_205 (ec27162_4222_1_980 A)

omit g in
theorem ec27162_4222_1_1028 :
    ∀ (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1024 A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1024 A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1024 A) (Nat.add k l) (Bool.or s t) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1024 A)

omit g in
theorem ec27162_4222_1_1030 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_236 (ec27162_4222_1_980 A)

omit g in
theorem ec27162_4222_1_1033 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_250 (ec27162_4222_1_980 A)

omit g in
theorem ec27162_4222_1_1036 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1024 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1024 A)

omit g in
theorem ec27162_4222_1_1037 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) ec27162_4222_1_127 (ec27162_4222_1_980 A) :=
  fun (A : Real) ↦ ec27162_4222_1_196 (ec27162_4222_1_980 A)

omit g in
theorem ec27162_4222_1_1038 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1026 A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1026 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1026 A)

omit g in
theorem ec27162_4222_1_1041 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 ec27162_4222_1_127 ec27162_4222_1_983 :=
  ec27162_4222_1_196 ec27162_4222_1_983

omit g in
theorem ec27162_4222_1_1042 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127 d) :=
  ec27162_4222_1_250 ec27162_4222_1_983

omit g in
theorem ec27162_4222_1_1043 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1026 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1026 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1026 A)

omit g in
theorem ec27162_4222_1_1045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127 d) :=
  ec27162_4222_1_236 ec27162_4222_1_983

omit g in
theorem ec27162_4222_1_1046 :
    ∀ (A y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1024 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1024 A) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1024 A) (Nat.add k l) Bool.false :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1024 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit g in
theorem ec27162_4222_1_1047 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_1044 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_1044 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_1044

omit g in
theorem ec27162_4222_1_1057 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) ec27162_4222_1_215 (ec27162_4222_1_997 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)

omit g in
theorem ec27162_4222_1_1059 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_215 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)

omit g in
theorem ec27162_4222_1_1060 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_215 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)

omit g in
theorem ec27162_4222_1_1061 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)

omit g in
theorem ec27162_4222_1_1069 :
    ∀ (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) (Nat.mul (Nat.succ n) k) s :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1071 :
    ∀ (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) (Nat.add k l) (Bool.or s t) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1072 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1074 :
    ∀ (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) (Nat.add k l) Bool.true :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1076 :
    ∀ (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1062 A) (Nat.add k l) Bool.false :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1077 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1062 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1062 A)

omit g in
theorem ec27162_4222_1_1101 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec27162_4222_1_765 A D κ H c S) (ec27162_4222_1_765 A D κ H c S))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_765 A D κ H c S)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_765 A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec27162_4222_1_765 A D κ H c S) (ec27162_4222_1_765 A D κ H c S)

omit g in
theorem ec27162_4222_1_1138 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1126 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_1126 A D κ H c S) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_1126 A D κ H c S)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_1126 A D κ H c S) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_1126 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1126 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1126 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_1126 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1126 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_1126 A D κ H c S)

omit g in
theorem ec27162_4222_1_1155 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) ec27162_4222_1_68 (ec27162_4222_1_468 A) :=
  fun (A : Real) ↦ ec27162_4222_1_721 A ec27162_4222_1_68 (ec27162_4222_1_35 A) (ec27162_4222_1_468 A) (ec27162_4222_1_704 A)

omit g in
theorem ec27162_4222_1_1236 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_409 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_136 ec27162_4222_1_66) :=
  fun (A : Real) ↦ ec27162_4222_1_844 A ec27162_4222_1_66 (ec27162_4222_1_409 A) (ec27162_4222_1_442 A) (ec27162_4222_1_856 A)

omit g in
theorem ec27162_4222_1_1237 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) ec27162_4222_1_85 (ec27162_4222_1_440 A) :=
  fun (A : Real) ↦ ec27162_4222_1_842 A ec27162_4222_1_85 (ec27162_4222_1_409 A) (ec27162_4222_1_440 A) (ec27162_4222_1_845 A)

omit g in
theorem ec27162_4222_1_1238 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) ec27162_4222_1_66 (ec27162_4222_1_442 A) :=
  fun (A : Real) ↦ ec27162_4222_1_849 A ec27162_4222_1_66 (ec27162_4222_1_409 A) (ec27162_4222_1_442 A) (ec27162_4222_1_856 A)

omit g in
theorem ec27162_4222_1_1244 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) ec27162_4222_1_68 (ec27162_4222_1_468 A) :=
  fun (A : Real) ↦ ec27162_4222_1_887 A ec27162_4222_1_68 (ec27162_4222_1_435 A) (ec27162_4222_1_468 A) (ec27162_4222_1_882 A)

omit g in
theorem ec27162_4222_1_1247 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_86 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_698 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec27162_4222_1_1151 A)

omit g in
theorem ec27162_4222_1_1259 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_73 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_742 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24484)) (ec27162_4222_1_1173 A)

omit g in
theorem ec27162_4222_1_1264 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) ec27162_4222_1_8 ec27162_4222_1_284 :=
  fun (A : Real) ↦ ec27162_4222_1_721 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1155 A)

omit g in
theorem ec27162_4222_1_1270 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1271 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1272 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1273 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1274 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1269 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1275 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1269 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1276 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1269 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1278 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1269 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1279 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1269 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1280 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 ec27162_4222_1_24 ec27162_4222_1_304 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 ec27162_4222_1_24 ec27162_4222_1_672 ec27162_4222_1_304 ec27162_4222_1_943

omit g in
theorem ec27162_4222_1_1312 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) ec27162_4222_1_39 ec27162_4222_1_279 :=
  fun (A : Real) ↦ ec27162_4222_1_842 A ec27162_4222_1_39 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_279 (ec27162_4222_1_1237 A)

omit g in
theorem ec27162_4222_1_1313 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_136 ec27162_4222_1_17) :=
  fun (A : Real) ↦ ec27162_4222_1_862 A ec27162_4222_1_17 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_324 (ec27162_4222_1_1238 A)

omit g in
theorem ec27162_4222_1_1314 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) ec27162_4222_1_17 ec27162_4222_1_324 :=
  fun (A : Real) ↦ ec27162_4222_1_849 A ec27162_4222_1_17 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_324 (ec27162_4222_1_1238 A)

omit g in
theorem ec27162_4222_1_1316 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) ec27162_4222_1_89 ec27162_4222_1_705 :=
  fun (A : Real) ↦ ec27162_4222_1_1023 A ec27162_4222_1_89 (ec27162_4222_1_435 A) ec27162_4222_1_705 (ec27162_4222_1_1021 A)

omit g in
theorem ec27162_4222_1_1320 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) ec27162_4222_1_68 ec27162_4222_1_897 :=
  fun (A : Real) ↦ ec27162_4222_1_1027 A ec27162_4222_1_68 (ec27162_4222_1_35 A) ec27162_4222_1_897 (ec27162_4222_1_1037 A)

omit g in
theorem ec27162_4222_1_1324 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) ec27162_4222_1_137 ec27162_4222_1_879 :=
  fun (A : Real) ↦ ec27162_4222_1_1061 A ec27162_4222_1_137 (ec27162_4222_1_77 A) ec27162_4222_1_879 (ec27162_4222_1_1057 A)

omit g in
theorem ec27162_4222_1_1325 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) ec27162_4222_1_8 ec27162_4222_1_284 :=
  fun (A : Real) ↦ ec27162_4222_1_887 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1244 A)

omit g in
theorem ec27162_4222_1_1388 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) ec27162_4222_1_6 ec27162_4222_1_376 :=
  fun (A : Real) ↦ ec27162_4222_1_1023 A ec27162_4222_1_6 ec27162_4222_1_475 ec27162_4222_1_376 (ec27162_4222_1_1316 A)

omit g in
theorem ec27162_4222_1_1396 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_980 A) ec27162_4222_1_8 ec27162_4222_1_284 :=
  fun (A : Real) ↦ ec27162_4222_1_1027 A ec27162_4222_1_8 ec27162_4222_1_703 ec27162_4222_1_284 (ec27162_4222_1_1320 A)

omit g in
theorem ec27162_4222_1_1402 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) ec27162_4222_1_92 ec27162_4222_1_516 :=
  fun (A : Real) ↦ ec27162_4222_1_1061 A ec27162_4222_1_92 ec27162_4222_1_475 ec27162_4222_1_516 (ec27162_4222_1_1324 A)

omit g in
theorem ec27162_4222_1_1449 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A) ec27162_4222_1_7 ec27162_4222_1_297 :=
  fun (A : Real) ↦ ec27162_4222_1_1061 A ec27162_4222_1_7 ec27162_4222_1_164 ec27162_4222_1_297 (ec27162_4222_1_1402 A)

end Setup

/-! ## Target -/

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

theorem ec74239_1292_1_23 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1292_1_11 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1292_1_11 P))) (ec74239_1292_1_11 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1292_1_11 P)

@[reducible] noncomputable def ec74239_1292_1_91 :
    Nat :=
  ec74239_1292_1_61 ec74239_1292_1_39

@[reducible] noncomputable def ec74239_1292_1_100 :
    Nat :=
  Nat.mul (nat_lit 64) ec74239_1292_1_91

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


