-- Prove2me | Definitions.hex_d5.hex_fd.Def_OAIQ844VE441
-- name    : OAIQ844VE441
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:03:27.894357+00:00
-- url     : https://prove2.me/theorems/d5fd0aa7-3ca4-5eab-8471-f22830910f71
-- title:
--   Definitions bundle OAIQ844VE441 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 83 declarations of OpenAI's Lean: 11 definitions and 72 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_368`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_159`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE432`, `OAIQ844VE434`, `OAIQ844VE435` and `OAIQ844VE436` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE446`, `OAIQ844VE447`, `OAIQ844VE448` and `OAIQ844VE449`.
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_55.hex_eb.Def_OAIQ844VE432
import Definitions.hex_50.hex_7d.Def_OAIQ844VE434
import Definitions.hex_1c.hex_12.Def_OAIQ844VE435
import Definitions.hex_c8.hex_72.Def_OAIQ844VE436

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
theorem ec27162_8072_1_6065 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_5738 H B

omit g in
theorem ec27162_8072_1_6071 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5769 H K

omit g in
theorem ec27162_8072_1_6085 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5614 H K

omit g in
theorem ec27162_8072_1_6096 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5731 H K

omit g in
theorem ec27162_8072_1_6098 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5669 H K

omit g in
theorem ec27162_8072_1_6127 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5699 H B

omit g in
theorem ec27162_8072_1_6132 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5606 H K

omit g in
theorem ec27162_8072_1_6211 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6071 H K

omit g in
theorem ec27162_8072_1_6233 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6096 H K

omit g in
theorem ec27162_8072_1_6247 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6132 H K

omit g in
theorem ec27162_8072_1_6250 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6015 H K

omit g in
theorem ec27162_8072_1_6274 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6098 H K

omit g in
theorem ec27162_8072_1_6279 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6065 H B

omit g in
theorem ec27162_8072_1_6307 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6127 H B

omit g in
theorem ec27162_8072_1_6402 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6279 H B

omit g in
theorem ec27162_8072_1_6420 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6247 H K

omit g in
theorem ec27162_8072_1_6454 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6274 H K

omit g in
theorem ec27162_8072_1_6457 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6307 H B

omit g in
theorem ec27162_8072_1_6462 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6211 H K

omit g in
theorem ec27162_8072_1_6473 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6233 H K

omit g in
theorem ec27162_8072_1_6594 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6457 H B

omit g in
theorem ec27162_8072_1_6608 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6473 H K

omit g in
theorem ec27162_8072_1_6627 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6462 H K

omit g in
theorem ec27162_8072_1_6640 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6454 H K

omit g in
theorem ec27162_8072_1_6642 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6420 H K

omit g in
theorem ec27162_8072_1_6643 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6402 H B

omit g in
theorem ec27162_8072_1_6781 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6642 H K

omit g in
theorem ec27162_8072_1_6836 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6627 H K

omit g in
theorem ec27162_8072_1_6852 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6640 H K

omit g in
theorem ec27162_8072_1_6864 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6594 H B

omit g in
theorem ec27162_8072_1_6879 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6608 H K

omit g in
theorem ec27162_8072_1_6898 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6643 H B

omit g in
theorem ec27162_8072_1_6994 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6898 H B

omit g in
theorem ec27162_8072_1_7008 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6864 H B

omit g in
theorem ec27162_8072_1_7013 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_6850 H K

omit g in
theorem ec27162_8072_1_7016 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6879 H K

omit g in
theorem ec27162_8072_1_7027 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_6860 H K

omit g in
theorem ec27162_8072_1_7053 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6852 H K

omit g in
theorem ec27162_8072_1_7054 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6836 H K

omit g in
theorem ec27162_8072_1_7081 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6781 H K

omit g in
theorem ec27162_8072_1_7171 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_6994 H B

omit g in
theorem ec27162_8072_1_7175 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7008 H B

omit g in
theorem ec27162_8072_1_7201 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7053 H K

omit g in
theorem ec27162_8072_1_7238 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_7013 H K

omit g in
theorem ec27162_8072_1_7250 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7016 H K

omit g in
theorem ec27162_8072_1_7265 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7054 H K

omit g in
theorem ec27162_8072_1_7286 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_7027 H K

omit g in
theorem ec27162_8072_1_7291 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7081 H K

omit g in
theorem ec27162_8072_1_7367 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_7171 H B

omit g in
theorem ec27162_8072_1_7374 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7201 H K

omit g in
theorem ec27162_8072_1_7389 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_7238 H K

omit g in
theorem ec27162_8072_1_7411 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7175 H B

omit g in
theorem ec27162_8072_1_7438 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7250 H K

omit g in
theorem ec27162_8072_1_7459 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_7286 H K

omit g in
theorem ec27162_8072_1_7460 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7291 H K

omit g in
theorem ec27162_8072_1_7474 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7265 H K

omit g in
theorem ec27162_8072_1_7570 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7438 H K

omit g in
theorem ec27162_8072_1_7574 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7411 H B

omit g in
theorem ec27162_8072_1_7575 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7474 H K

omit g in
theorem ec27162_8072_1_7576 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7460 H K

omit g in
theorem ec27162_8072_1_7590 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_7459 H K

omit g in
theorem ec27162_8072_1_7592 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7374 H K

omit g in
theorem ec27162_8072_1_7599 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_7367 H B

omit g in
theorem ec27162_8072_1_7602 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_7389 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_149

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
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
@[reducible] noncomputable def ec27420_2864_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_132

omit hy in
@[reducible] noncomputable def ec27420_2864_1_186 :
    Nat :=
  ec27420_2864_1_149 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_207 :
    Nat :=
  ec27420_2864_1_149 ec27420_2864_1_21

omit hy in
@[reducible] noncomputable def ec27420_2864_1_225 :
    Nat :=
  ec27420_2864_1_149 ec27420_2864_1_53

omit hy in
@[reducible] noncomputable def ec27420_2864_1_227 :
    Nat :=
  Nat.mul (nat_lit 61479) ec27420_2864_1_207

omit hy in
@[reducible] noncomputable def ec27420_2864_1_230 :
    Nat :=
  Nat.mul (nat_lit 69) ec27420_2864_1_207

omit hy in
@[reducible] noncomputable def ec27420_2864_1_251 :
    Nat :=
  ec27420_2864_1_149 ec27420_2864_1_90

omit hy in
@[reducible] noncomputable def ec27420_2864_1_266 :
    Nat :=
  Nat.mul (nat_lit 6) ec27420_2864_1_251

omit hy in
@[reducible] noncomputable def ec27420_2864_1_368 :
    Nat :=
  Nat.add ec27420_2864_1_266 ec27420_2864_1_186

omit hy in
theorem ec27420_2864_1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488

omit hy in
theorem ec27420_2864_1_537 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 ec27420_2864_1_132 ec27420_2864_1_488 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488

omit hy in
theorem ec27420_2864_1_549 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 ec27420_2864_1_74 ec27420_2864_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513

omit hy in
theorem ec27420_2864_1_556 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 ec27420_2864_1_82 ec27420_2864_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512

omit hy in
theorem ec27420_2864_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) ec27420_2864_1_78 (ec27420_2864_1_520 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)

omit hy in
theorem ec27420_2864_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 ec27420_2864_1_76 ec27420_2864_1_532 :=
  ec27420_2864_1_116 ec27420_2864_1_532

omit hy in
theorem ec27420_2864_1_695 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 ec27420_2864_1_90 ec27420_2864_1_377 :=
  ec27420_2864_1_535 ec27420_2864_1_90 ec27420_2864_1_31 ec27420_2864_1_377 ec27420_2864_1_537

omit hy in
theorem ec27420_2864_1_727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 ec27420_2864_1_53 ec27420_2864_1_271 :=
  ec27420_2864_1_535 ec27420_2864_1_53 ec27420_2864_1_33 ec27420_2864_1_271 ec27420_2864_1_695

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


