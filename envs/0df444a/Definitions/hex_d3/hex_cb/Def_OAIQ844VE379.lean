-- Prove2me | Definitions.hex_d3.hex_cb.Def_OAIQ844VE379
-- name    : OAIQ844VE379
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:31:18.805652+00:00
-- url     : https://prove2.me/theorems/d3cb8a0b-63ee-576f-aabb-dbcee797d323
-- title:
--   Definitions bundle OAIQ844VE379 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 756 declarations of OpenAI's Lean: 713 definitions and 43 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_151` and 673 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE368`, `OAIQ844VE370` and `OAIQ844VE372` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE382`, `OAIQ844VE383`, `OAIQ844VE385`, `OAIQ844VE386`, `OAIQ844VE387`, `OAIQ844VE388`, `OAIQ844VE389` and `OAIQ844VE390`.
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
import Definitions.hex_d4.hex_df.Def_OAIQ844VE368
import Definitions.hex_5a.hex_90.Def_OAIQ844VE370
import Definitions.hex_1a.hex_5b.Def_OAIQ844VE372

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
theorem ec27162_8072_1_4688 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4454 H K

omit g in
theorem ec27162_8072_1_4764 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4453 H K

omit g in
theorem ec27162_8072_1_4786 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4437 H K

omit g in
theorem ec27162_8072_1_4821 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_4482 H K

omit g in
theorem ec27162_8072_1_4824 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4489 H K

omit g in
theorem ec27162_8072_1_4825 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4457 H K

omit g in
theorem ec27162_8072_1_4838 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4501 H K

omit g in
theorem ec27162_8072_1_4889 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4619 H B K θ

omit g in
theorem ec27162_8072_1_4891 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4614 H B K θ

omit g in
theorem ec27162_8072_1_4895 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4618 H B K θ

omit g in
theorem ec27162_8072_1_4896 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4596 H B K θ

omit g in
theorem ec27162_8072_1_4897 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4587 H B K θ

omit g in
theorem ec27162_8072_1_4900 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4597 H B K θ

omit g in
theorem ec27162_8072_1_4911 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4603 H B K θ

omit g in
theorem ec27162_8072_1_4918 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4616 H B K θ

omit g in
theorem ec27162_8072_1_4927 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4591 H B K θ

omit g in
theorem ec27162_8072_1_5035 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4786 H K

omit g in
theorem ec27162_8072_1_5038 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4825 H K

omit g in
theorem ec27162_8072_1_5056 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4824 H K

omit g in
theorem ec27162_8072_1_5086 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_4821 H K

omit g in
theorem ec27162_8072_1_5095 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4838 H K

omit g in
theorem ec27162_8072_1_5098 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4772 H K

omit g in
theorem ec27162_8072_1_5101 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4764 H K

omit g in
theorem ec27162_8072_1_5153 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4688 H K

omit g in
theorem ec27162_8072_1_5191 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4889 H B K θ

omit g in
theorem ec27162_8072_1_5194 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4911 H B K θ

omit g in
theorem ec27162_8072_1_5196 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4918 H B K θ

omit g in
theorem ec27162_8072_1_5199 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4927 H B K θ

omit g in
theorem ec27162_8072_1_5200 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4923 H B K θ

omit g in
theorem ec27162_8072_1_5201 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4893 H B K θ

omit g in
theorem ec27162_8072_1_5205 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4896 H B K θ

omit g in
theorem ec27162_8072_1_5211 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4900 H B K θ

omit g in
theorem ec27162_8072_1_5225 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4891 H B K θ

omit g in
theorem ec27162_8072_1_5226 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4895 H B K θ

omit g in
theorem ec27162_8072_1_5228 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4897 H B K θ

omit g in
theorem ec27162_8072_1_5244 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_4931 A D κ H c S

omit g in
theorem ec27162_8072_1_5321 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5153 H K

omit g in
theorem ec27162_8072_1_5422 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_5086 H K

omit g in
theorem ec27162_8072_1_5495 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5200 H B K θ

omit g in
theorem ec27162_8072_1_5501 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5225 H B K θ

omit g in
theorem ec27162_8072_1_5522 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5201 H B K θ

omit g in
theorem ec27162_8072_1_5524 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5226 H B K θ

omit g in
theorem ec27162_8072_1_5544 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_5244 A D κ H c S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec74239_1547_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) ec74239_1547_1_45 ec74239_1547_1_248 ec74239_1547_1_261

@[reducible] noncomputable def ec74239_1547_1_427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385

@[reducible] noncomputable def ec74239_1547_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386

@[reducible] noncomputable def ec74239_1547_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_81 (ec74239_1547_1_0 P) (ec74239_1547_1_378 P)

@[reducible] noncomputable def ec74239_1547_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399

@[reducible] noncomputable def ec74239_1547_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_68 ec74239_1547_1_232 (ec74239_1547_1_304 P)

@[reducible] noncomputable def ec74239_1547_1_449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)

@[reducible] noncomputable def ec74239_1547_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1547_1_447 P)

@[reducible] noncomputable def ec74239_1547_1_469 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_460 P)

@[reducible] noncomputable def ec74239_1547_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_38) :=
  ec74239_1547_1_370 ec74239_1547_1_240

@[reducible] noncomputable def ec74239_1547_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_36 (ec74239_1547_1_250 P) ec74239_1547_1_334

@[reducible] noncomputable def ec74239_1547_1_472 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_370 (ec74239_1547_1_249 P)

@[reducible] noncomputable def ec74239_1547_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec74239_1547_1_129 ec74239_1547_1_470

@[reducible] noncomputable def ec74239_1547_1_488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_123 (ec74239_1547_1_63 P) (ec74239_1547_1_440 P)

@[reducible] noncomputable def ec74239_1547_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_129 (ec74239_1547_1_472 P)

@[reducible] noncomputable def ec74239_1547_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_70 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_471 P)

@[reducible] noncomputable def ec74239_1547_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) ec74239_1547_1_64 (ec74239_1547_1_253 P) ec74239_1547_1_400

@[reducible] noncomputable def ec74239_1547_1_518 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_112 (ec74239_1547_1_0 P) (ec74239_1547_1_497 P)

@[reducible] noncomputable def ec74239_1547_1_524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)

@[reducible] noncomputable def ec74239_1547_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_165 (ec74239_1547_1_63 P) (ec74239_1547_1_518 P)

@[reducible] noncomputable def ec74239_1547_1_546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_160 (ec74239_1547_1_259 P) (ec74239_1547_1_488 P)

@[reducible] noncomputable def ec74239_1547_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_185) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_185 (ec74239_1547_1_241 P) (ec74239_1547_1_546 P)

@[reducible] noncomputable def ec74239_1547_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_182 (ec74239_1547_1_259 P) (ec74239_1547_1_542 P)

@[reducible] noncomputable def ec74239_1547_1_582 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_210 (ec74239_1547_1_49 P) (ec74239_1547_1_569 P)

@[reducible] noncomputable def ec74239_1547_1_588 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_213 (ec74239_1547_1_241 P) (ec74239_1547_1_570 P)

@[reducible] noncomputable def ec74239_1547_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_223 (ec74239_1547_1_139 P) (ec74239_1547_1_582 P)

@[reducible] noncomputable def ec74239_1547_1_594 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_226 (ec74239_1547_1_49 P) (ec74239_1547_1_588 P)

@[reducible] noncomputable def ec74239_1547_1_600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_235 (ec74239_1547_1_74 P) (ec74239_1547_1_590 P)

@[reducible] noncomputable def ec74239_1547_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_233 (ec74239_1547_1_253 P) (ec74239_1547_1_594 P)

@[reducible] noncomputable def ec74239_1547_1_611 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_246 (ec74239_1547_1_47 P) (ec74239_1547_1_605 P)

@[reducible] noncomputable def ec74239_1547_1_616 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_247 (ec74239_1547_1_469 P) (ec74239_1547_1_600 P)

@[reducible] noncomputable def ec74239_1547_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_254 (ec74239_1547_1_127 P) (ec74239_1547_1_611 P)

@[reducible] noncomputable def ec74239_1547_1_620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_264 (ec74239_1547_1_317 P) (ec74239_1547_1_617 P)

@[reducible] noncomputable def ec74239_1547_1_622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_255) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_255 (ec74239_1547_1_447 P) (ec74239_1547_1_616 P)

@[reducible] noncomputable def ec74239_1547_1_624 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_278 (ec74239_1547_1_85 P) (ec74239_1547_1_620 P)

@[reducible] noncomputable def ec74239_1547_1_626 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_269 (ec74239_1547_1_127 P) (ec74239_1547_1_622 P)

@[reducible] noncomputable def ec74239_1547_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_287) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_287 (ec74239_1547_1_252 P) (ec74239_1547_1_624 P)

@[reducible] noncomputable def ec74239_1547_1_631 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_272) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_272 (ec74239_1547_1_304 P) (ec74239_1547_1_626 P)

@[reducible] noncomputable def ec74239_1547_1_636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)

@[reducible] noncomputable def ec74239_1547_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_285 (ec74239_1547_1_33 P) (ec74239_1547_1_631 P)

@[reducible] noncomputable def ec74239_1547_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)

@[reducible] noncomputable def ec74239_1830_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_2 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1830_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_5 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_1830_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec74239_1830_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1830_1_3

@[reducible] noncomputable def ec74239_1830_1_12 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1830_1_2 P)

@[reducible] noncomputable def ec74239_1830_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_1

@[reducible] noncomputable def ec74239_1830_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_17

@[reducible] noncomputable def ec74239_1830_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_24

@[reducible] noncomputable def ec74239_1830_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_27

@[reducible] noncomputable def ec74239_1830_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 376352493316))

@[reducible] noncomputable def ec74239_1830_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec74239_1830_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_30

@[reducible] noncomputable def ec74239_1830_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_33 (ec74239_1830_1_2 P)

@[reducible] noncomputable def ec74239_1830_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_35

@[reducible] noncomputable def ec74239_1830_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_37

@[reducible] noncomputable def ec74239_1830_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_38

@[reducible] noncomputable def ec74239_1830_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_36 P ec74239_1830_1_13

@[reducible] noncomputable def ec74239_1830_1_43 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_36 P ec74239_1830_1_15

@[reducible] noncomputable def ec74239_1830_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1830_1_43 P)

@[reducible] noncomputable def ec74239_1830_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_40

@[reducible] noncomputable def ec74239_1830_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1830_1_42 P)

@[reducible] noncomputable def ec74239_1830_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1830_1_43 P)

@[reducible] noncomputable def ec74239_1830_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_47

@[reducible] noncomputable def ec74239_1830_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1830_1_45 P)

@[reducible] noncomputable def ec74239_1830_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_51

@[reducible] noncomputable def ec74239_1830_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_53

@[reducible] noncomputable def ec74239_1830_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_54

@[reducible] noncomputable def ec74239_1830_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_1 ec74239_1830_1_46 ec74239_1830_1_31

@[reducible] noncomputable def ec74239_1830_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1830_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec74239_1830_1_3 ec74239_1830_1_71 ec74239_1830_1_32

@[reducible] noncomputable def ec74239_1830_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94

@[reducible] noncomputable def ec74239_1830_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_17 (ec74239_1830_1_52 P) ec74239_1830_1_74

@[reducible] noncomputable def ec74239_1830_1_127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_24 (ec74239_1830_1_43 P) (ec74239_1830_1_108 P)

@[reducible] noncomputable def ec74239_1830_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_27 (ec74239_1830_1_49 P) (ec74239_1830_1_127 P)

@[reducible] noncomputable def ec74239_1830_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_30 (ec74239_1830_1_12 P) (ec74239_1830_1_139 P)

@[reducible] noncomputable def ec74239_1830_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_35 (ec74239_1830_1_50 P) (ec74239_1830_1_140 P)

@[reducible] noncomputable def ec74239_1830_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_37 ec74239_1830_1_75 (ec74239_1830_1_146 P)

@[reducible] noncomputable def ec74239_1830_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_38 (ec74239_1830_1_7 P) (ec74239_1830_1_151 P)

@[reducible] noncomputable def ec74239_1830_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_40 (ec74239_1830_1_5 P) (ec74239_1830_1_153 P)

@[reducible] noncomputable def ec74239_1830_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_47 ec74239_1830_1_9 (ec74239_1830_1_154 P)

@[reducible] noncomputable def ec74239_1830_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_51 ec74239_1830_1_8 (ec74239_1830_1_155 P)

@[reducible] noncomputable def ec74239_1830_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_53 ec74239_1830_1_6 (ec74239_1830_1_156 P)

@[reducible] noncomputable def ec74239_1830_1_160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) ec74239_1830_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) ec74239_1830_1_54 ec74239_1830_1_10 (ec74239_1830_1_158 P)

@[reducible] noncomputable def ec74239_1830_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)

namespace Setup

variable {P} (C : Setup P)

/-- Factor converting a normalized cost to a height bound at the given label. -/
def rate (i : Label P) : ℝ := P.σ.zeta * height P C.T i / (8 * P.σ.n)

@[reducible] noncomputable def ec74239_2671_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2671_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2671_1_12 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C

@[reducible] noncomputable def ec74239_2671_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2671_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_2671_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_11 P)

@[reducible] noncomputable def ec74239_2671_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec74239_2671_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_8

@[reducible] noncomputable def ec74239_2671_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_2671_1_5

@[reducible] noncomputable def ec74239_2671_1_31 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_0 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)

@[reducible] noncomputable def ec74239_2671_1_35 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_0 (ec74239_2671_1_12 P C)

@[reducible] noncomputable def ec74239_2671_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_0 (ec74239_2671_1_6 P)

@[reducible] noncomputable def ec74239_2671_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_24 P)

@[reducible] noncomputable def ec74239_2671_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_25

@[reducible] noncomputable def ec74239_2671_1_47 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_35 P C)

@[reducible] noncomputable def ec74239_2671_1_51 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_31 P C)

@[reducible] noncomputable def ec74239_2671_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_36 P)

@[reducible] noncomputable def ec74239_2671_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_44

@[reducible] noncomputable def ec74239_2671_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) (nat_lit 1) ec74239_2671_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 342304883847052721912848))

@[reducible] noncomputable def ec74239_2671_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_56

@[reducible] noncomputable def ec74239_2671_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec74239_2671_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec74239_2671_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_60

@[reducible] noncomputable def ec74239_2671_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 (ec74239_2671_1_36 P)

@[reducible] noncomputable def ec74239_2671_1_68 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_39 (ec74239_2671_1_31 P C)

@[reducible] noncomputable def ec74239_2671_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_66

@[reducible] noncomputable def ec74239_2671_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_64 (ec74239_2671_1_11 P)

@[reducible] noncomputable def ec74239_2671_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_71

@[reducible] noncomputable def ec74239_2671_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_73

@[reducible] noncomputable def ec74239_2671_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_67 P ec74239_2671_1_33

@[reducible] noncomputable def ec74239_2671_1_77 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_68 P C (ec74239_2671_1_36 P)

@[reducible] noncomputable def ec74239_2671_1_79 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_68 P C ec74239_2671_1_33

@[reducible] noncomputable def ec74239_2671_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_2671_1_20

@[reducible] noncomputable def ec74239_2671_1_81 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2671_1_80 P)

@[reducible] noncomputable def ec74239_2671_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_72 P ec74239_2671_1_27

@[reducible] noncomputable def ec74239_2671_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 ec74239_2671_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2671_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_72 P ec74239_2671_1_28

@[reducible] noncomputable def ec74239_2671_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_8 ec74239_2671_1_33 ec74239_2671_1_58

@[reducible] noncomputable def ec74239_2671_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_75

@[reducible] noncomputable def ec74239_2671_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2671_1_83 P)

@[reducible] noncomputable def ec74239_2671_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_80 P)

@[reducible] noncomputable def ec74239_2671_1_92 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_77 P C)

@[reducible] noncomputable def ec74239_2671_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_82 P)

@[reducible] noncomputable def ec74239_2671_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_81 P)

@[reducible] noncomputable def ec74239_2671_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_84 P)

@[reducible] noncomputable def ec74239_2671_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_90 P)

@[reducible] noncomputable def ec74239_2671_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P)

@[reducible] noncomputable def ec74239_2671_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_88

@[reducible] noncomputable def ec74239_2671_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_103

@[reducible] noncomputable def ec74239_2671_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_101 P)

@[reducible] noncomputable def ec74239_2671_1_108 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_39 (ec74239_2671_1_77 P C)

@[reducible] noncomputable def ec74239_2671_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_105

@[reducible] noncomputable def ec74239_2671_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 ec74239_2671_1_78 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2671_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_109

@[reducible] noncomputable def ec74239_2671_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2671_1_112 P)

@[reducible] noncomputable def ec74239_2671_1_117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_116 P)

@[reducible] noncomputable def ec74239_2671_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_113

@[reducible] noncomputable def ec74239_2671_1_120 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_68 P C (ec74239_2671_1_76 P)

@[reducible] noncomputable def ec74239_2671_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_118

@[reducible] noncomputable def ec74239_2671_1_122 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_39 (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)

@[reducible] noncomputable def ec74239_2671_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_25 ec74239_2671_1_50 ec74239_2671_1_86

@[reducible] noncomputable def ec74239_2671_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_121

@[reducible] noncomputable def ec74239_2671_1_125 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_122 P C)

@[reducible] noncomputable def ec74239_2671_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 ec74239_2671_1_33 (ec74239_2671_1_101 P)

@[reducible] noncomputable def ec74239_2671_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_124

@[reducible] noncomputable def ec74239_2671_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_128

@[reducible] noncomputable def ec74239_2671_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_2671_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec74239_2671_1_5 ec74239_2671_1_107 ec74239_2671_1_62

@[reducible] noncomputable def ec74239_2671_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_129

@[reducible] noncomputable def ec74239_2671_1_133 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Max.max.{0} Real Real.instMax (ec74239_2671_1_122 P C) ec74239_2671_1_30

@[reducible] noncomputable def ec74239_2671_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_131

@[reducible] noncomputable def ec74239_2671_1_135 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec74239_2671_1_122 P C)

@[reducible] noncomputable def ec74239_2671_1_137 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_133 P C)

@[reducible] noncomputable def ec74239_2671_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_134

@[reducible] noncomputable def ec74239_2671_1_139 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_0 (ec74239_2671_1_135 P C)

@[reducible] noncomputable def ec74239_2671_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_138

@[reducible] noncomputable def ec74239_2671_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_44 ec74239_2671_1_14 ec74239_2671_1_123

@[reducible] noncomputable def ec74239_2671_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130

@[reducible] noncomputable def ec74239_2671_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec74239_2671_1_33 (ec74239_2671_1_82 P)) (ec74239_2671_1_36 P)

@[reducible] noncomputable def ec74239_2671_1_147 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_108 P C (ec74239_2671_1_101 P)

@[reducible] noncomputable def ec74239_2671_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_39 (ec74239_2671_1_126 P) ec74239_2671_1_33

@[reducible] noncomputable def ec74239_2671_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_140

@[reducible] noncomputable def ec74239_2671_1_150 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_147 P C)

@[reducible] noncomputable def ec74239_2671_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_149

@[reducible] noncomputable def ec74239_2671_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_151

@[reducible] noncomputable def ec74239_2671_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_152

@[reducible] noncomputable def ec74239_2671_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_153

@[reducible] noncomputable def ec74239_2671_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_155

@[reducible] noncomputable def ec74239_2671_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_156

@[reducible] noncomputable def ec74239_2671_1_158 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_39 (ec74239_2671_1_146 P) (ec74239_2671_1_31 P C)

@[reducible] noncomputable def ec74239_2671_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2671_1_67 P (ec74239_2671_1_148 P)

@[reducible] noncomputable def ec74239_2671_1_160 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_158 P C)

@[reducible] noncomputable def ec74239_2671_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_157

@[reducible] noncomputable def ec74239_2671_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_161

@[reducible] noncomputable def ec74239_2671_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_162

@[reducible] noncomputable def ec74239_2671_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_163

@[reducible] noncomputable def ec74239_2671_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_164

@[reducible] noncomputable def ec74239_2671_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_165

@[reducible] noncomputable def ec74239_2671_1_171 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_68 P C (ec74239_2671_1_159 P)

@[reducible] noncomputable def ec74239_2671_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_56 ec74239_2671_1_93 ec74239_2671_1_141

@[reducible] noncomputable def ec74239_2671_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_60 (ec74239_2671_1_84 P) ec74239_2671_1_179

@[reducible] noncomputable def ec74239_2671_1_247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_66 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_2671_1_225 P)

@[reducible] noncomputable def ec74239_2671_1_285 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_71 (ec74239_2671_1_139 P C) (ec74239_2671_1_247 P)

@[reducible] noncomputable def ec74239_2671_1_298 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_73 ec74239_2671_1_46 (ec74239_2671_1_285 P C)

@[reducible] noncomputable def ec74239_2671_1_326 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_75 (ec74239_2671_1_99 P) (ec74239_2671_1_298 P C)

@[reducible] noncomputable def ec74239_2671_1_334 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_88 (ec74239_2671_1_21 P) (ec74239_2671_1_326 P C)

@[reducible] noncomputable def ec74239_2671_1_338 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_103 (ec74239_2671_1_117 P) (ec74239_2671_1_334 P C)

@[reducible] noncomputable def ec74239_2671_1_349 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_105 (ec74239_2671_1_112 P) (ec74239_2671_1_338 P C)

@[reducible] noncomputable def ec74239_2671_1_357 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_109 (ec74239_2671_1_160 P C) (ec74239_2671_1_349 P C)

@[reducible] noncomputable def ec74239_2671_1_360 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_113 (ec74239_2671_1_51 P C) (ec74239_2671_1_357 P C)

@[reducible] noncomputable def ec74239_2671_1_362 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_118 (ec74239_2671_1_97 P) (ec74239_2671_1_360 P C)

@[reducible] noncomputable def ec74239_2671_1_366 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_121 (ec74239_2671_1_80 P) (ec74239_2671_1_362 P C)

@[reducible] noncomputable def ec74239_2671_1_370 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_124 (ec74239_2671_1_133 P C) (ec74239_2671_1_366 P C)

@[reducible] noncomputable def ec74239_2671_1_372 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_128 (ec74239_2671_1_122 P C) (ec74239_2671_1_370 P C)

@[reducible] noncomputable def ec74239_2671_1_373 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_129 (ec74239_2671_1_52 P) (ec74239_2671_1_372 P C)

@[reducible] noncomputable def ec74239_2671_1_374 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_131 (ec74239_2671_1_91 P) (ec74239_2671_1_373 P C)

@[reducible] noncomputable def ec74239_2671_1_376 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_134 (ec74239_2671_1_19 P) (ec74239_2671_1_374 P C)

@[reducible] noncomputable def ec74239_2671_1_379 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_138 (ec74239_2671_1_125 P C) (ec74239_2671_1_376 P C)

@[reducible] noncomputable def ec74239_2671_1_381 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_140 (ec74239_2671_1_100 P) (ec74239_2671_1_379 P C)

@[reducible] noncomputable def ec74239_2671_1_383 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_149 (ec74239_2671_1_47 P C) (ec74239_2671_1_381 P C)

@[reducible] noncomputable def ec74239_2671_1_385 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_151 (ec74239_2671_1_106 P) (ec74239_2671_1_383 P C)

@[reducible] noncomputable def ec74239_2671_1_387 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_152 (ec74239_2671_1_83 P) (ec74239_2671_1_385 P C)

@[reducible] noncomputable def ec74239_2671_1_391 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_153 (ec74239_2671_1_95 P) (ec74239_2671_1_387 P C)

@[reducible] noncomputable def ec74239_2671_1_392 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_155 (ec74239_2671_1_150 P C) (ec74239_2671_1_391 P C)

@[reducible] noncomputable def ec74239_2671_1_393 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_156 (ec74239_2671_1_92 P C) (ec74239_2671_1_392 P C)

@[reducible] noncomputable def ec74239_2671_1_396 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_157 ec74239_2671_1_110 (ec74239_2671_1_393 P C)

@[reducible] noncomputable def ec74239_2671_1_397 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_161 (ec74239_2671_1_41 P) (ec74239_2671_1_396 P C)

@[reducible] noncomputable def ec74239_2671_1_398 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_162 ec74239_2671_1_59 (ec74239_2671_1_397 P C)

@[reducible] noncomputable def ec74239_2671_1_399 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_163 (ec74239_2671_1_137 P C) (ec74239_2671_1_398 P C)

@[reducible] noncomputable def ec74239_2671_1_400 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_164 ec74239_2671_1_17 (ec74239_2671_1_399 P C)

@[reducible] noncomputable def ec74239_2671_1_402 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 342304883847052721912848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 342304883847052721912848) ec74239_2671_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 342304883847052721912848) ec74239_2671_1_165 ec74239_2671_1_15 (ec74239_2671_1_400 P C)

@[reducible] noncomputable def ec74239_2671_1_406 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 342304883847052721912848) ec74239_2671_1_166 (ec74239_2671_1_402 P C)

@[reducible] noncomputable def ec74239_2838_1_1 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2838_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2838_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_11 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C

@[reducible] noncomputable def ec74239_2838_1_13 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

@[reducible] noncomputable def ec74239_2838_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2838_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec74239_2838_1_7

@[reducible] noncomputable def ec74239_2838_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec74239_2838_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_10

@[reducible] noncomputable def ec74239_2838_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_6 P)

@[reducible] noncomputable def ec74239_2838_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_2838_1_5

@[reducible] noncomputable def ec74239_2838_1_30 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_0 (ec74239_2838_1_11 P C)

@[reducible] noncomputable def ec74239_2838_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_0 (ec74239_2838_1_1 P)

@[reducible] noncomputable def ec74239_2838_1_38 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_0 (ec74239_2838_1_13 P C)

@[reducible] noncomputable def ec74239_2838_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_23 P)

@[reducible] noncomputable def ec74239_2838_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_25

@[reducible] noncomputable def ec74239_2838_1_48 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C)

@[reducible] noncomputable def ec74239_2838_1_50 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)

@[reducible] noncomputable def ec74239_2838_1_51 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_32 P)

@[reducible] noncomputable def ec74239_2838_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_41

@[reducible] noncomputable def ec74239_2838_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6528849103574016))

@[reducible] noncomputable def ec74239_2838_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec74239_2838_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_53

@[reducible] noncomputable def ec74239_2838_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_61

@[reducible] noncomputable def ec74239_2838_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P)

@[reducible] noncomputable def ec74239_2838_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_65

@[reducible] noncomputable def ec74239_2838_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_68

@[reducible] noncomputable def ec74239_2838_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_69

@[reducible] noncomputable def ec74239_2838_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_67 P ec74239_2838_1_24

@[reducible] noncomputable def ec74239_2838_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_46 ec74239_2838_1_62 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2838_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_67 P ec74239_2838_1_27

@[reducible] noncomputable def ec74239_2838_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_10 ec74239_2838_1_16 ec74239_2838_1_59

@[reducible] noncomputable def ec74239_2838_1_79 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2838_1_76 P)

@[reducible] noncomputable def ec74239_2838_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_74

@[reducible] noncomputable def ec74239_2838_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_77 P)

@[reducible] noncomputable def ec74239_2838_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_75 P)

@[reducible] noncomputable def ec74239_2838_1_88 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P)

@[reducible] noncomputable def ec74239_2838_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_80

@[reducible] noncomputable def ec74239_2838_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)

@[reducible] noncomputable def ec74239_2838_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_88 P)

@[reducible] noncomputable def ec74239_2838_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_89

@[reducible] noncomputable def ec74239_2838_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_93

@[reducible] noncomputable def ec74239_2838_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_95

@[reducible] noncomputable def ec74239_2838_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_98

@[reducible] noncomputable def ec74239_2838_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_46 ec74239_2838_1_84 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_2838_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2838_1_100 P)

@[reducible] noncomputable def ec74239_2838_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_99

@[reducible] noncomputable def ec74239_2838_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)

@[reducible] noncomputable def ec74239_2838_1_108 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_46 (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)

@[reducible] noncomputable def ec74239_2838_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec74239_2838_1_33 (ec74239_2838_1_77 P)

@[reducible] noncomputable def ec74239_2838_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_106

@[reducible] noncomputable def ec74239_2838_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_46 ec74239_2838_1_33 (ec74239_2838_1_88 P)

@[reducible] noncomputable def ec74239_2838_1_113 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_108 P C)

@[reducible] noncomputable def ec74239_2838_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_110

@[reducible] noncomputable def ec74239_2838_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_112 P)

@[reducible] noncomputable def ec74239_2838_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_114

@[reducible] noncomputable def ec74239_2838_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec74239_2838_1_112 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec74239_2838_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_2838_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec74239_2838_1_5 ec74239_2838_1_94 ec74239_2838_1_60

@[reducible] noncomputable def ec74239_2838_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_116

@[reducible] noncomputable def ec74239_2838_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_120

@[reducible] noncomputable def ec74239_2838_1_124 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Max.max.{0} Real Real.instMax (ec74239_2838_1_108 P C) ec74239_2838_1_36

@[reducible] noncomputable def ec74239_2838_1_126 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_124 P C)

@[reducible] noncomputable def ec74239_2838_1_127 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_46 (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)

@[reducible] noncomputable def ec74239_2838_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_123

@[reducible] noncomputable def ec74239_2838_1_129 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_0 (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec74239_2838_1_108 P C))

@[reducible] noncomputable def ec74239_2838_1_130 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_127 P C)

@[reducible] noncomputable def ec74239_2838_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_128

@[reducible] noncomputable def ec74239_2838_1_132 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_129 P C)

@[reducible] noncomputable def ec74239_2838_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_25 ec74239_2838_1_81 ec74239_2838_1_78

@[reducible] noncomputable def ec74239_2838_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119

@[reducible] noncomputable def ec74239_2838_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_131

@[reducible] noncomputable def ec74239_2838_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_138

@[reducible] noncomputable def ec74239_2838_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_139

@[reducible] noncomputable def ec74239_2838_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_140

@[reducible] noncomputable def ec74239_2838_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_141

@[reducible] noncomputable def ec74239_2838_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_142

@[reducible] noncomputable def ec74239_2838_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_143

@[reducible] noncomputable def ec74239_2838_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_41 ec74239_2838_1_17 ec74239_2838_1_133

@[reducible] noncomputable def ec74239_2838_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_46 ec74239_2838_1_71 (ec74239_2838_1_109 P)

@[reducible] noncomputable def ec74239_2838_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_147 P)

@[reducible] noncomputable def ec74239_2838_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2838_1_46 (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)

@[reducible] noncomputable def ec74239_2838_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)

@[reducible] noncomputable def ec74239_2838_1_193 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_46 (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)

@[reducible] noncomputable def ec74239_2838_1_196 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_193 P C)

@[reducible] noncomputable def ec74239_2838_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_53 (ec74239_2838_1_75 P) ec74239_2838_1_146

@[reducible] noncomputable def ec74239_2838_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_2838_1_201 P)

@[reducible] noncomputable def ec74239_2838_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec74239_2838_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec74239_2838_1_7 (ec74239_2838_1_147 P) (ec74239_2838_1_118 P)

@[reducible] noncomputable def ec74239_2838_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)

@[reducible] noncomputable def ec74239_2838_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_65 ec74239_2838_1_19 (ec74239_2838_1_218 P)

@[reducible] noncomputable def ec74239_2838_1_251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_68 (ec74239_2838_1_32 P) (ec74239_2838_1_241 P)

@[reducible] noncomputable def ec74239_2838_1_273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_69 (ec74239_2838_1_86 P) (ec74239_2838_1_251 P)

@[reducible] noncomputable def ec74239_2838_1_286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_74 (ec74239_2838_1_26 P) (ec74239_2838_1_273 P)

@[reducible] noncomputable def ec74239_2838_1_314 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_80 (ec74239_2838_1_196 P C) (ec74239_2838_1_286 P)

@[reducible] noncomputable def ec74239_2838_1_321 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_89 (ec74239_2838_1_175 P) (ec74239_2838_1_314 P C)

@[reducible] noncomputable def ec74239_2838_1_325 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_93 (ec74239_2838_1_50 P C) (ec74239_2838_1_321 P C)

@[reducible] noncomputable def ec74239_2838_1_331 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_95 (ec74239_2838_1_130 P C) (ec74239_2838_1_325 P C)

@[reducible] noncomputable def ec74239_2838_1_333 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_98 (ec74239_2838_1_107 P) (ec74239_2838_1_331 P C)

@[reducible] noncomputable def ec74239_2838_1_335 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_99 (ec74239_2838_1_151 P) (ec74239_2838_1_333 P C)

@[reducible] noncomputable def ec74239_2838_1_336 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_106 (ec74239_2838_1_51 P) (ec74239_2838_1_335 P C)

@[reducible] noncomputable def ec74239_2838_1_338 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_110 (ec74239_2838_1_100 P) (ec74239_2838_1_336 P C)

@[reducible] noncomputable def ec74239_2838_1_340 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_114 (ec74239_2838_1_113 P C) (ec74239_2838_1_338 P C)

@[reducible] noncomputable def ec74239_2838_1_342 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_116 (ec74239_2838_1_91 P) (ec74239_2838_1_340 P C)

@[reducible] noncomputable def ec74239_2838_1_343 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_120 (ec74239_2838_1_48 P C) (ec74239_2838_1_342 P C)

@[reducible] noncomputable def ec74239_2838_1_347 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_123 (ec74239_2838_1_115 P) (ec74239_2838_1_343 P C)

@[reducible] noncomputable def ec74239_2838_1_348 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_128 ec74239_2838_1_15 (ec74239_2838_1_347 P C)

@[reducible] noncomputable def ec74239_2838_1_349 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_131 (ec74239_2838_1_76 P) (ec74239_2838_1_348 P C)

@[reducible] noncomputable def ec74239_2838_1_350 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_138 (ec74239_2838_1_92 P) (ec74239_2838_1_349 P C)

@[reducible] noncomputable def ec74239_2838_1_352 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_139 (ec74239_2838_1_83 P) (ec74239_2838_1_350 P C)

@[reducible] noncomputable def ec74239_2838_1_355 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_140 ec74239_2838_1_96 (ec74239_2838_1_352 P C)

@[reducible] noncomputable def ec74239_2838_1_356 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_141 (ec74239_2838_1_40 P) (ec74239_2838_1_355 P C)

@[reducible] noncomputable def ec74239_2838_1_357 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_142 (ec74239_2838_1_132 P C) (ec74239_2838_1_356 P C)

@[reducible] noncomputable def ec74239_2838_1_360 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) ec74239_2838_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) ec74239_2838_1_143 (ec74239_2838_1_126 P C) (ec74239_2838_1_357 P C)

@[reducible] noncomputable def ec74239_2838_1_364 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)

@[reducible] noncomputable def ec74239_2838_1_642 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_129 P C

@[reducible] noncomputable def ec74239_2838_1_643 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_38 P C

@[reducible] noncomputable def ec74239_2838_1_644 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_108 P C

@[reducible] noncomputable def ec74239_2838_1_646 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_124 P C

@[reducible] noncomputable def ec74239_2838_1_647 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_30 P C

@[reducible] noncomputable def ec74239_2838_1_649 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_127 P C

@[reducible] noncomputable def ec74239_2838_1_655 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_193 P C

@[reducible] noncomputable def ec74239_2993_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_2993_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) (nat_lit 1)

@[reducible] noncomputable def ec74239_2993_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2993_1_7 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C

@[reducible] noncomputable def ec74239_2993_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2993_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_2993_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec74239_2993_1_15 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_2993_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_5

@[reducible] noncomputable def ec74239_2993_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_2993_1_4

@[reducible] noncomputable def ec74239_2993_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec74239_2993_1_13

@[reducible] noncomputable def ec74239_2993_1_25 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec74239_2993_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_6 P)

@[reducible] noncomputable def ec74239_2993_1_28 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_1 (ec74239_2993_1_7 P C)

@[reducible] noncomputable def ec74239_2993_1_30 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_0 (ec74239_2993_1_6 P)

@[reducible] noncomputable def ec74239_2993_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_1 (ec74239_2993_1_9 P)

@[reducible] noncomputable def ec74239_2993_1_32 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_1 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)

@[reducible] noncomputable def ec74239_2993_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_14 (ec74239_2993_1_6 P)

@[reducible] noncomputable def ec74239_2993_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_18

@[reducible] noncomputable def ec74239_2993_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_2993_1_36 P)

@[reducible] noncomputable def ec74239_2993_1_48 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height P (ec74239_2993_1_7 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec74239_2993_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_30 P)

@[reducible] noncomputable def ec74239_2993_1_51 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Decidable (@Eq.{1} (Fin (ec74239_2993_1_11 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ instDecidableEqFin (ec74239_2993_1_11 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec74239_2993_1_53 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_31 P)

@[reducible] noncomputable def ec74239_2993_1_55 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_28 P C)

@[reducible] noncomputable def ec74239_2993_1_56 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_32 P C)

@[reducible] noncomputable def ec74239_2993_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2993_1_53 P)

@[reducible] noncomputable def ec74239_2993_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_45 P)

@[reducible] noncomputable def ec74239_2993_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_42

@[reducible] noncomputable def ec74239_2993_1_65 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_2993_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec74239_2993_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) (nat_lit 1) ec74239_2993_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16383000054067100))

@[reducible] noncomputable def ec74239_2993_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_64

@[reducible] noncomputable def ec74239_2993_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec74239_2993_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec74239_2993_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (ec74239_2993_1_31 P)

@[reducible] noncomputable def ec74239_2993_1_79 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_28 P C)

@[reducible] noncomputable def ec74239_2993_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_72

@[reducible] noncomputable def ec74239_2993_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_80

@[reducible] noncomputable def ec74239_2993_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_65 P ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_87 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_79 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_2993_1_88 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (ec74239_2993_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_2993_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_84

@[reducible] noncomputable def ec74239_2993_1_90 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_87 P C)

@[reducible] noncomputable def ec74239_2993_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_88 P)

@[reducible] noncomputable def ec74239_2993_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_86 (ec74239_2993_1_6 P)

@[reducible] noncomputable def ec74239_2993_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_78 P ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_89

@[reducible] noncomputable def ec74239_2993_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_81 (ec74239_2993_1_30 P)

@[reducible] noncomputable def ec74239_2993_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_76 (ec74239_2993_1_6 P) ec74239_2993_1_23

@[reducible] noncomputable def ec74239_2993_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_97 P)

@[reducible] noncomputable def ec74239_2993_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_96

@[reducible] noncomputable def ec74239_2993_1_107 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_87 P C)

@[reducible] noncomputable def ec74239_2993_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_100 P)

@[reducible] noncomputable def ec74239_2993_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_0 (ec74239_2993_1_100 P)

@[reducible] noncomputable def ec74239_2993_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_104

@[reducible] noncomputable def ec74239_2993_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_109 P)

@[reducible] noncomputable def ec74239_2993_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_110

@[reducible] noncomputable def ec74239_2993_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_112

@[reducible] noncomputable def ec74239_2993_1_115 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_107 P C (ec74239_2993_1_30 P)

@[reducible] noncomputable def ec74239_2993_1_116 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_79 P C (ec74239_2993_1_85 P)

@[reducible] noncomputable def ec74239_2993_1_117 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_88 P) (ec74239_2993_1_32 P C)

@[reducible] noncomputable def ec74239_2993_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_114

@[reducible] noncomputable def ec74239_2993_1_120 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_117 P C)

@[reducible] noncomputable def ec74239_2993_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_118

@[reducible] noncomputable def ec74239_2993_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (ec74239_2993_1_97 P) ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 ec74239_2993_1_95 (ec74239_2993_1_31 P)

@[reducible] noncomputable def ec74239_2993_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_121

@[reducible] noncomputable def ec74239_2993_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_124 P)

@[reducible] noncomputable def ec74239_2993_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_86 (ec74239_2993_1_100 P)

@[reducible] noncomputable def ec74239_2993_1_131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_0 (ec74239_2993_1_124 P)

@[reducible] noncomputable def ec74239_2993_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_125

@[reducible] noncomputable def ec74239_2993_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_78 P (ec74239_2993_1_109 P)

@[reducible] noncomputable def ec74239_2993_1_136 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_81 (ec74239_2993_1_109 P)

@[reducible] noncomputable def ec74239_2993_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_5 ec74239_2993_1_102 ec74239_2993_1_70

@[reducible] noncomputable def ec74239_2993_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec74239_2993_1_124 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec74239_2993_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_132

@[reducible] noncomputable def ec74239_2993_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_131 P)

@[reducible] noncomputable def ec74239_2993_1_142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_135 P)

@[reducible] noncomputable def ec74239_2993_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_140

@[reducible] noncomputable def ec74239_2993_1_144 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_92 P) (ec74239_2993_1_87 P C)

@[reducible] noncomputable def ec74239_2993_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_143

@[reducible] noncomputable def ec74239_2993_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_65 P (ec74239_2993_1_123 P)

@[reducible] noncomputable def ec74239_2993_1_147 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_144 P C)

@[reducible] noncomputable def ec74239_2993_1_148 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (Real.exp (ec74239_2993_1_41 (ec74239_2993_1_14 (@OfNat.ofNat.{0} Real (nat_lit 210) (@instOfNatAtLeastTwo.{0} Real (nat_lit 210) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 209) (instOfNatNat (nat_lit 209))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (ec74239_2993_1_87 P C)

@[reducible] noncomputable def ec74239_2993_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_145

@[reducible] noncomputable def ec74239_2993_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_149

@[reducible] noncomputable def ec74239_2993_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_150

@[reducible] noncomputable def ec74239_2993_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (ec74239_2993_1_130 P) (ec74239_2993_1_31 P)

@[reducible] noncomputable def ec74239_2993_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec74239_2993_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec74239_2993_1_13 (ec74239_2993_1_31 P) (ec74239_2993_1_139 P)

@[reducible] noncomputable def ec74239_2993_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_152

@[reducible] noncomputable def ec74239_2993_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_41 (ec74239_2993_1_136 P) ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_153 P)

@[reducible] noncomputable def ec74239_2993_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_155

@[reducible] noncomputable def ec74239_2993_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_2993_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec74239_2993_1_4 ec74239_2993_1_134 ec74239_2993_1_73

@[reducible] noncomputable def ec74239_2993_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_158

@[reducible] noncomputable def ec74239_2993_1_161 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_79 P C (ec74239_2993_1_146 P)

@[reducible] noncomputable def ec74239_2993_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec74239_2993_1_22 (ec74239_2993_1_154 P)

@[reducible] noncomputable def ec74239_2993_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_160

@[reducible] noncomputable def ec74239_2993_1_174 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_62 (ec74239_2993_1_67 P (ec74239_2993_1_48 P C)) (ec74239_2993_1_124 P)

@[reducible] noncomputable def ec74239_2993_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_2993_1_21 ec74239_2993_1_159

@[reducible] noncomputable def ec74239_2993_1_188 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_153 P) (ec74239_2993_1_32 P C)

@[reducible] noncomputable def ec74239_2993_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_2993_1_78 P (ec74239_2993_1_156 P)

@[reducible] noncomputable def ec74239_2993_1_193 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_188 P C)

@[reducible] noncomputable def ec74239_2993_1_209 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @ite.{1} Real (@Eq.{1} (Fin (ec74239_2993_1_11 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec74239_2993_1_51 P) (ec74239_2993_1_87 P C) (ec74239_2993_1_148 P C)

@[reducible] noncomputable def ec74239_2993_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_18 ec74239_2993_1_134 ec74239_2993_1_137

@[reducible] noncomputable def ec74239_2993_1_216 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_62 (ec74239_2993_1_144 P C) (ec74239_2993_1_124 P)

@[reducible] noncomputable def ec74239_2993_1_219 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_41 (ec74239_2993_1_144 P C) (ec74239_2993_1_131 P)

@[reducible] noncomputable def ec74239_2993_1_222 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2993_1_219 P C)

@[reducible] noncomputable def ec74239_2993_1_233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_42 (ec74239_2993_1_6 P) ec74239_2993_1_215

@[reducible] noncomputable def ec74239_2993_1_275 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_64 (ec74239_2993_1_193 P C) (ec74239_2993_1_233 P)

@[reducible] noncomputable def ec74239_2993_1_306 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_72 (ec74239_2993_1_157 P) (ec74239_2993_1_275 P C)

@[reducible] noncomputable def ec74239_2993_1_313 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_80 (ec74239_2993_1_56 P C) (ec74239_2993_1_306 P C)

@[reducible] noncomputable def ec74239_2993_1_324 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_84 (ec74239_2993_1_222 P C) (ec74239_2993_1_313 P C)

@[reducible] noncomputable def ec74239_2993_1_329 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_89 (ec74239_2993_1_147 P C) (ec74239_2993_1_324 P C)

@[reducible] noncomputable def ec74239_2993_1_332 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_96 (ec74239_2993_1_141 P) (ec74239_2993_1_329 P C)

@[reducible] noncomputable def ec74239_2993_1_334 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_104 (ec74239_2993_1_120 P C) (ec74239_2993_1_332 P C)

@[reducible] noncomputable def ec74239_2993_1_337 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_110 (ec74239_2993_1_91 P) (ec74239_2993_1_334 P C)

@[reducible] noncomputable def ec74239_2993_1_341 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_112 (ec74239_2993_1_53 P) (ec74239_2993_1_337 P C)

@[reducible] noncomputable def ec74239_2993_1_342 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_114 (ec74239_2993_1_103 P) (ec74239_2993_1_341 P C)

@[reducible] noncomputable def ec74239_2993_1_344 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_118 (ec74239_2993_1_90 P C) (ec74239_2993_1_342 P C)

@[reducible] noncomputable def ec74239_2993_1_345 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_121 (ec74239_2993_1_126 P) (ec74239_2993_1_344 P C)

@[reducible] noncomputable def ec74239_2993_1_346 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_125 (ec74239_2993_1_63 P) (ec74239_2993_1_345 P C)

@[reducible] noncomputable def ec74239_2993_1_349 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_132 (ec74239_2993_1_15 P) (ec74239_2993_1_346 P C)

@[reducible] noncomputable def ec74239_2993_1_351 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_140 (ec74239_2993_1_111 P) (ec74239_2993_1_349 P C)

@[reducible] noncomputable def ec74239_2993_1_352 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_143 (ec74239_2993_1_55 P C) (ec74239_2993_1_351 P C)

@[reducible] noncomputable def ec74239_2993_1_353 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_145 (ec74239_2993_1_49 P) (ec74239_2993_1_352 P C)

@[reducible] noncomputable def ec74239_2993_1_354 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_149 ec74239_2993_1_17 (ec74239_2993_1_353 P C)

@[reducible] noncomputable def ec74239_2993_1_355 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_150 (ec74239_2993_1_36 P) (ec74239_2993_1_354 P C)

@[reducible] noncomputable def ec74239_2993_1_357 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_152 (ec74239_2993_1_108 P) (ec74239_2993_1_355 P C)

@[reducible] noncomputable def ec74239_2993_1_358 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_155 (ec74239_2993_1_26 P) (ec74239_2993_1_357 P C)

@[reducible] noncomputable def ec74239_2993_1_359 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_158 ec74239_2993_1_16 (ec74239_2993_1_358 P C)

@[reducible] noncomputable def ec74239_2993_1_361 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000054067100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000054067100) ec74239_2993_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000054067100) ec74239_2993_1_160 (ec74239_2993_1_142 P) (ec74239_2993_1_359 P C)

@[reducible] noncomputable def ec74239_2993_1_364 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000054067100) ec74239_2993_1_166 (ec74239_2993_1_361 P C)

@[reducible] noncomputable def ec74239_2993_1_604 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_87 P C

@[reducible] noncomputable def ec74239_2993_1_607 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_32 P C

@[reducible] noncomputable def ec74239_2993_1_608 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_188 P C

@[reducible] noncomputable def ec74239_2993_1_609 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_117 P C

@[reducible] noncomputable def ec74239_2993_1_610 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_144 P C

@[reducible] noncomputable def ec74239_2993_1_611 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_161 P C

@[reducible] noncomputable def ec74239_2993_1_612 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_116 P C

@[reducible] noncomputable def ec74239_2993_1_617 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_115 P C

@[reducible] noncomputable def ec74239_2993_1_621 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_219 P C

@[reducible] noncomputable def ec74239_2993_1_622 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2993_1_28 P C

@[reducible] noncomputable def ec74239_3176_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_3176_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_8 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

@[reducible] noncomputable def ec74239_3176_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_3176_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_22 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_3176_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_31 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C

@[reducible] noncomputable def ec74239_3176_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_34 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C

@[reducible] noncomputable def ec74239_3176_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_3176_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_3176_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_3176_1_42 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_31 P C i

@[reducible] noncomputable def ec74239_3176_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_12

@[reducible] noncomputable def ec74239_3176_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_3176_1_18

@[reducible] noncomputable def ec74239_3176_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec74239_3176_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_3176_1_6

@[reducible] noncomputable def ec74239_3176_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_0

@[reducible] noncomputable def ec74239_3176_1_54 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_31 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec74239_3176_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_24

@[reducible] noncomputable def ec74239_3176_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_17

@[reducible] noncomputable def ec74239_3176_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_3176_1_25

@[reducible] noncomputable def ec74239_3176_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_3176_1_16

@[reducible] noncomputable def ec74239_3176_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_3176_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec74239_3176_1_0

@[reducible] noncomputable def ec74239_3176_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_4 P)

@[reducible] noncomputable def ec74239_3176_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec74239_3176_1_19

@[reducible] noncomputable def ec74239_3176_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

@[reducible] noncomputable def ec74239_3176_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_13

@[reducible] noncomputable def ec74239_3176_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_3176_1_33

@[reducible] noncomputable def ec74239_3176_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_3176_1_1

@[reducible] noncomputable def ec74239_3176_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_3

@[reducible] noncomputable def ec74239_3176_1_72 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_14 (ec74239_3176_1_8 P C)

@[reducible] noncomputable def ec74239_3176_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_20 (ec74239_3176_1_4 P)

@[reducible] noncomputable def ec74239_3176_1_79 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height P (ec74239_3176_1_34 P C) i

@[reducible] noncomputable def ec74239_3176_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_5 (ec74239_3176_1_4 P)

@[reducible] noncomputable def ec74239_3176_1_81 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_14 (ec74239_3176_1_34 P C)

@[reducible] noncomputable def ec74239_3176_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_14 (ec74239_3176_1_22 P)

@[reducible] noncomputable def ec74239_3176_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_3176_1_65

@[reducible] noncomputable def ec74239_3176_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_3176_1_73 P)

@[reducible] noncomputable def ec74239_3176_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_64

@[reducible] noncomputable def ec74239_3176_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53

@[reducible] noncomputable def ec74239_3176_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_50 P)

@[reducible] noncomputable def ec74239_3176_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_56

@[reducible] noncomputable def ec74239_3176_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec74239_3176_1_61 P)

@[reducible] noncomputable def ec74239_3176_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_3176_1_48

@[reducible] noncomputable def ec74239_3176_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_3176_1_59

@[reducible] noncomputable def ec74239_3176_1_107 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Decidable (@Eq.{1} (Fin (ec74239_3176_1_10 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ instDecidableEqFin (ec74239_3176_1_10 P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec74239_3176_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_3176_1_61 P)

@[reducible] noncomputable def ec74239_3176_1_110 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_54 P C)

@[reducible] noncomputable def ec74239_3176_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_46

@[reducible] noncomputable def ec74239_3176_1_112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_3176_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec74239_3176_1_53

@[reducible] noncomputable def ec74239_3176_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_55

@[reducible] noncomputable def ec74239_3176_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_3176_1_67

@[reducible] noncomputable def ec74239_3176_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_68

@[reducible] noncomputable def ec74239_3176_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_84 P)

@[reducible] noncomputable def ec74239_3176_1_132 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_72 P C)

@[reducible] noncomputable def ec74239_3176_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_80 P)

@[reducible] noncomputable def ec74239_3176_1_142 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_81 P C)

@[reducible] noncomputable def ec74239_3176_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_116

@[reducible] noncomputable def ec74239_3176_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_3176_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_3176_1_96

@[reducible] noncomputable def ec74239_3176_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_93 P)

@[reducible] noncomputable def ec74239_3176_1_161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_121 P)

@[reducible] noncomputable def ec74239_3176_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_113

@[reducible] noncomputable def ec74239_3176_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_102

@[reducible] noncomputable def ec74239_3176_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_95

@[reducible] noncomputable def ec74239_3176_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_111

@[reducible] noncomputable def ec74239_3176_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec74239_3176_1_97 P)

@[reducible] noncomputable def ec74239_3176_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec74239_3176_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960))

@[reducible] noncomputable def ec74239_3176_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_173

@[reducible] noncomputable def ec74239_3176_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6788401819125114995984))

@[reducible] noncomputable def ec74239_3176_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec74239_3176_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_156

@[reducible] noncomputable def ec74239_3176_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec74239_3176_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_163

@[reducible] noncomputable def ec74239_3176_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec74239_3176_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 388212548))

@[reducible] noncomputable def ec74239_3176_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec74239_3176_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

@[reducible] noncomputable def ec74239_3176_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec74239_3176_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec74239_3176_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63759253825652))

@[reducible] noncomputable def ec74239_3176_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec74239_3176_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (ec74239_3176_1_84 P)

@[reducible] noncomputable def ec74239_3176_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_188

@[reducible] noncomputable def ec74239_3176_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_196

@[reducible] noncomputable def ec74239_3176_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_200

@[reducible] noncomputable def ec74239_3176_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_3176_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_112 (ec74239_3176_1_97 P)

@[reducible] noncomputable def ec74239_3176_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_254

@[reducible] noncomputable def ec74239_3176_1_265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_3176_1_4 P)

@[reducible] noncomputable def ec74239_3176_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_246

@[reducible] noncomputable def ec74239_3176_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_252

@[reducible] noncomputable def ec74239_3176_1_274 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_3176_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (ec74239_3176_1_93 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_3176_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_263

@[reducible] noncomputable def ec74239_3176_1_285 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_274 P C)

@[reducible] noncomputable def ec74239_3176_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_268

@[reducible] noncomputable def ec74239_3176_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_271

@[reducible] noncomputable def ec74239_3176_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_273 (ec74239_3176_1_4 P)

@[reducible] noncomputable def ec74239_3176_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_280 P)

@[reducible] noncomputable def ec74239_3176_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_291

@[reducible] noncomputable def ec74239_3176_1_299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_231 P ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_288

@[reducible] noncomputable def ec74239_3176_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_238 (ec74239_3176_1_80 P)

@[reducible] noncomputable def ec74239_3176_1_307 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_265 P ec74239_3176_1_49

@[reducible] noncomputable def ec74239_3176_1_308 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 ec74239_3176_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_3176_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_265 P ec74239_3176_1_47

@[reducible] noncomputable def ec74239_3176_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_3176_1_24 ec74239_3176_1_39 ec74239_3176_1_198

@[reducible] noncomputable def ec74239_3176_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_3176_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec74239_3176_1_1 ec74239_3176_1_36 ec74239_3176_1_194

@[reducible] noncomputable def ec74239_3176_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_304 P)

@[reducible] noncomputable def ec74239_3176_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_297

@[reducible] noncomputable def ec74239_3176_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_60 (ec74239_3176_1_61 P) ec74239_3176_1_216

@[reducible] noncomputable def ec74239_3176_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_303

@[reducible] noncomputable def ec74239_3176_1_319 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_3176_1_308 P)

@[reducible] noncomputable def ec74239_3176_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_309 P)

@[reducible] noncomputable def ec74239_3176_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_307 P)

@[reducible] noncomputable def ec74239_3176_1_328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_319 P)

@[reducible] noncomputable def ec74239_3176_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_5 (ec74239_3176_1_307 P)

@[reducible] noncomputable def ec74239_3176_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_316

@[reducible] noncomputable def ec74239_3176_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_3176_1_13 ec74239_3176_1_131 ec74239_3176_1_187

@[reducible] noncomputable def ec74239_3176_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec74239_3176_1_322 P)

@[reducible] noncomputable def ec74239_3176_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_333

@[reducible] noncomputable def ec74239_3176_1_343 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_332 P)

@[reducible] noncomputable def ec74239_3176_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_342

@[reducible] noncomputable def ec74239_3176_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_3176_1_375 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)

@[reducible] noncomputable def ec74239_3176_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_365

@[reducible] noncomputable def ec74239_3176_1_385 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_375 P C)

@[reducible] noncomputable def ec74239_3176_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_377

@[reducible] noncomputable def ec74239_3176_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_3176_1_55 ec74239_3176_1_44 ec74239_3176_1_310

@[reducible] noncomputable def ec74239_3176_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_3176_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec74239_3176_1_67 ec74239_3176_1_43 ec74239_3176_1_311

@[reducible] noncomputable def ec74239_3176_1_395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 ec74239_3176_1_321 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_3176_1_402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_3176_1_395 P)

@[reducible] noncomputable def ec74239_3176_1_403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 ec74239_3176_1_295 (ec74239_3176_1_84 P)

@[reducible] noncomputable def ec74239_3176_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_390

@[reducible] noncomputable def ec74239_3176_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_403 P)

@[reducible] noncomputable def ec74239_3176_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_402 P)

@[reducible] noncomputable def ec74239_3176_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_408

@[reducible] noncomputable def ec74239_3176_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_261 P (ec74239_3176_1_315 P)

@[reducible] noncomputable def ec74239_3176_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_273 (ec74239_3176_1_307 P)

@[reducible] noncomputable def ec74239_3176_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_5 (ec74239_3176_1_403 P)

@[reducible] noncomputable def ec74239_3176_1_433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_238 (ec74239_3176_1_332 P)

@[reducible] noncomputable def ec74239_3176_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_231 P (ec74239_3176_1_332 P)

@[reducible] noncomputable def ec74239_3176_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_3176_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_3176_1_18 ec74239_3176_1_317 ec74239_3176_1_205

@[reducible] noncomputable def ec74239_3176_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec74239_3176_1_403 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec74239_3176_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_429 P)

@[reducible] noncomputable def ec74239_3176_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_3176_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_3176_1_16 ec74239_3176_1_317 ec74239_3176_1_221

@[reducible] noncomputable def ec74239_3176_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_3176_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec74239_3176_1_25 ec74239_3176_1_317 ec74239_3176_1_201

@[reducible] noncomputable def ec74239_3176_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_422

@[reducible] noncomputable def ec74239_3176_1_451 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_434 P)

@[reducible] noncomputable def ec74239_3176_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_3176_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec74239_3176_1_33 (ec74239_3176_1_322 P) ec74239_3176_1_210

@[reducible] noncomputable def ec74239_3176_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_419 P) (ec74239_3176_1_40 P)

@[reducible] noncomputable def ec74239_3176_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec74239_3176_1_115 ec74239_3176_1_393

@[reducible] noncomputable def ec74239_3176_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_3176_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec74239_3176_1_6 ec74239_3176_1_347 ec74239_3176_1_214

@[reducible] noncomputable def ec74239_3176_1_474 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (ec74239_3176_1_402 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_3176_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_0) :=
  ec74239_3176_1_60 ec74239_3176_1_366 ec74239_3176_1_216

@[reducible] noncomputable def ec74239_3176_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_3 ec74239_3176_1_366 ec74239_3176_1_204

@[reducible] noncomputable def ec74239_3176_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_474 P)

@[reducible] noncomputable def ec74239_3176_1_485 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)

@[reducible] noncomputable def ec74239_3176_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_3176_1_113) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_3176_1_113 ec74239_3176_1_36 ec74239_3176_1_391

@[reducible] noncomputable def ec74239_3176_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_3176_1_58 ec74239_3176_1_445

@[reducible] noncomputable def ec74239_3176_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_157 (ec74239_3176_1_425 P)

@[reducible] noncomputable def ec74239_3176_1_503 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_485 P C)

@[reducible] noncomputable def ec74239_3176_1_508 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_17 (ec74239_3176_1_395 P) ec74239_3176_1_193

@[reducible] noncomputable def ec74239_3176_1_514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (ec74239_3176_1_426 P) (ec74239_3176_1_84 P)

@[reducible] noncomputable def ec74239_3176_1_515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_3176_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_3176_1_59 ec74239_3176_1_43 ec74239_3176_1_443

@[reducible] noncomputable def ec74239_3176_1_517 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec74239_3176_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec74239_3176_1_19 (ec74239_3176_1_84 P) (ec74239_3176_1_440 P)

@[reducible] noncomputable def ec74239_3176_1_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_3176_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_3176_1_48 ec74239_3176_1_44 ec74239_3176_1_439

@[reducible] noncomputable def ec74239_3176_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_3176_1_52 ec74239_3176_1_465

@[reducible] noncomputable def ec74239_3176_1_525 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_114 (ec74239_3176_1_433 P) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_3176_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec74239_3176_1_65 (ec74239_3176_1_61 P) (ec74239_3176_1_453 P)

@[reducible] noncomputable def ec74239_3176_1_528 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_514 P)

@[reducible] noncomputable def ec74239_3176_1_535 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C)

@[reducible] noncomputable def ec74239_3176_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_3176_1_64 (ec74239_3176_1_322 P) ec74239_3176_1_337

@[reducible] noncomputable def ec74239_3176_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_12 (ec74239_3176_1_451 P) ec74239_3176_1_218

@[reducible] noncomputable def ec74239_3176_1_542 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_474 P) (ec74239_3176_1_72 P C)

@[reducible] noncomputable def ec74239_3176_1_543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53) :=
  ec74239_3176_1_112 ec74239_3176_1_39 ec74239_3176_1_477

@[reducible] noncomputable def ec74239_3176_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_3176_1_162 ec74239_3176_1_486

@[reducible] noncomputable def ec74239_3176_1_557 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec74239_3176_1_62 (ec74239_3176_1_517 P)

@[reducible] noncomputable def ec74239_3176_1_559 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_542 P C)

@[reducible] noncomputable def ec74239_3176_1_569 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_79 P C i)) (ec74239_3176_1_403 P)

@[reducible] noncomputable def ec74239_3176_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_3176_1_104 ec74239_3176_1_518

@[reducible] noncomputable def ec74239_3176_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_3176_1_106 ec74239_3176_1_515

@[reducible] noncomputable def ec74239_3176_1_583 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_3176_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_261 P ec74239_3176_1_477

@[reducible] noncomputable def ec74239_3176_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec74239_3176_1_91 (ec74239_3176_1_527 P)

@[reducible] noncomputable def ec74239_3176_1_602 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_56 (ec74239_3176_1_110 P C) (ec74239_3176_1_508 P)

@[reducible] noncomputable def ec74239_3176_1_604 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)

@[reducible] noncomputable def ec74239_3176_1_607 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_231 P (ec74239_3176_1_525 P)

@[reducible] noncomputable def ec74239_3176_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec74239_3176_1_157 ec74239_3176_1_543

@[reducible] noncomputable def ec74239_3176_1_614 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_604 P C)

@[reducible] noncomputable def ec74239_3176_1_625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_157 (ec74239_3176_1_583 P)

@[reducible] noncomputable def ec74239_3176_1_635 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)

@[reducible] noncomputable def ec74239_3176_1_640 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_635 P C)

@[reducible] noncomputable def ec74239_3176_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_68 (ec74239_3176_1_322 P) ec74239_3176_1_481

@[reducible] noncomputable def ec74239_3176_1_648 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_102 (ec74239_3176_1_4 P) (ec74239_3176_1_602 P C)

@[reducible] noncomputable def ec74239_3176_1_653 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @ite.{1} Real (@Eq.{1} (Fin (ec74239_3176_1_10 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec74239_3176_1_107 P i) (ec74239_3176_1_274 P C) (ec74239_3176_1_485 P C)

@[reducible] noncomputable def ec74239_3176_1_672 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_46 ec74239_3176_1_317 (ec74239_3176_1_541 P)

@[reducible] noncomputable def ec74239_3176_1_676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_3176_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_3176_1_95 ec74239_3176_1_317 (ec74239_3176_1_536 P)

@[reducible] noncomputable def ec74239_3176_1_705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_3176_1_166 (ec74239_3176_1_676 P)

@[reducible] noncomputable def ec74239_3176_1_729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_116 ec74239_3176_1_317 (ec74239_3176_1_644 P)

@[reducible] noncomputable def ec74239_3176_1_733 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_163 (ec74239_3176_1_309 P) (ec74239_3176_1_648 P C)

@[reducible] noncomputable def ec74239_3176_1_742 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_165 (ec74239_3176_1_635 P C) (ec74239_3176_1_403 P)

@[reducible] noncomputable def ec74239_3176_1_746 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_114 (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)

@[reducible] noncomputable def ec74239_3176_1_749 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_746 P C)

@[reducible] noncomputable def ec74239_3176_1_759 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_111 ec74239_3176_1_366 (ec74239_3176_1_672 P)

@[reducible] noncomputable def ec74239_3176_1_761 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_200) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_200 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_733 P C)

@[reducible] noncomputable def ec74239_3176_1_763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_156 (ec74239_3176_1_97 P) (ec74239_3176_1_729 P)

@[reducible] noncomputable def ec74239_3176_1_787 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_173 (ec74239_3176_1_97 P) (ec74239_3176_1_759 P)

@[reducible] noncomputable def ec74239_3176_1_790 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_196 (ec74239_3176_1_61 P) (ec74239_3176_1_763 P)

@[reducible] noncomputable def ec74239_3176_1_806 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_252 (ec74239_3176_1_37 P) (ec74239_3176_1_790 P)

@[reducible] noncomputable def ec74239_3176_1_815 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_254 (ec74239_3176_1_385 P C) (ec74239_3176_1_761 P C)

@[reducible] noncomputable def ec74239_3176_1_819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_188 (ec74239_3176_1_309 P) (ec74239_3176_1_787 P)

@[reducible] noncomputable def ec74239_3176_1_827 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_271) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_271 ec74239_3176_1_39 (ec74239_3176_1_806 P)

@[reducible] noncomputable def ec74239_3176_1_837 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_819 P)

@[reducible] noncomputable def ec74239_3176_1_844 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_263) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_263 (ec74239_3176_1_294 P) (ec74239_3176_1_815 P C)

@[reducible] noncomputable def ec74239_3176_1_846 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_291 ec74239_3176_1_44 (ec74239_3176_1_827 P)

@[reducible] noncomputable def ec74239_3176_1_848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_268 ec74239_3176_1_39 (ec74239_3176_1_837 P)

@[reducible] noncomputable def ec74239_3176_1_856 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_297 ec74239_3176_1_36 (ec74239_3176_1_846 P)

@[reducible] noncomputable def ec74239_3176_1_857 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_281) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_281 (ec74239_3176_1_132 P C) (ec74239_3176_1_844 P C)

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


