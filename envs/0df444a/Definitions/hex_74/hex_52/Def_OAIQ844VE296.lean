-- Prove2me | Definitions.hex_74.hex_52.Def_OAIQ844VE296
-- name    : OAIQ844VE296
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:12:36.938407+00:00
-- url     : https://prove2.me/theorems/74521748-7f18-5663-86d1-31a6f6ddbcdc
-- title:
--   Definitions bundle OAIQ844VE296 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 63 declarations of OpenAI's Lean: 4 definitions and 59 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_278`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE277`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE281`, `OAIQ844VE282` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE301`, `OAIQ844VE303`, `OAIQ844VE305`, `OAIQ844VE307` and `OAIQ844VE308`.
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
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_38.hex_e3.Def_OAIQ844VE279
import Definitions.hex_38.hex_e9.Def_OAIQ844VE280
import Definitions.hex_69.hex_84.Def_OAIQ844VE281
import Definitions.hex_89.hex_d4.Def_OAIQ844VE282
import Definitions.hex_b6.hex_9e.Def_OAIQ844VE283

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
theorem ec27162_7006_1_2124 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1754 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 582760)) (ec27162_7006_1_2082 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2128 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) (ec27162_7006_1_753 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_1796 H K ec27162_7006_1_362 (ec27162_7006_1_753 H K) (ec27162_7006_1_1562 H K) (ec27162_7006_1_2085 H K)

omit g in
theorem ec27162_7006_1_2146 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT B (ec27162_7006_1_1593 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1593 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_7006_1_1593 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_7006_1_2137 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2199 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec27162_7006_1_707 (ec27162_7006_1_2030 A D κ H c B K S) ec27162_7006_1_216 (ec27162_7006_1_1381 A D κ H c S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2035 A D κ H c B K S ec27162_7006_1_216 (ec27162_7006_1_315 A H) (ec27162_7006_1_1381 A D κ H c S) (ec27162_7006_1_2193 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2203 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec27162_7006_1_707 (ec27162_7006_1_2030 A D κ H c B K S) ec27162_7006_1_119 (ec27162_7006_1_1175 A D κ H c S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2035 A D κ H c B K S ec27162_7006_1_119 (ec27162_7006_1_504 A H) (ec27162_7006_1_1175 A D κ H c S) (ec27162_7006_1_2199 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2219 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_151 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_851) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_851 (ec27162_7006_1_151 H) (ec27162_7006_1_2051 A D κ H c B K S) (ec27162_7006_1_2209 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2233 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_151 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_881) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_881 (ec27162_7006_1_151 H) (ec27162_7006_1_2057 A D κ H c B K S) (ec27162_7006_1_2210 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2246 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_81 H) ec27162_7006_1_1423 → @Eq.{1} Real (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1372 ec27162_7006_1_1423) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) ec27162_7006_1_1372 ec27162_7006_1_1423 (ec27162_7006_1_2219 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2265 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_1017 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_824) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_824 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2029 A D κ H c B K S) (ec27162_7006_1_2220 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2292 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_1017 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_860) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_860 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2044 A D κ H c B K S) (ec27162_7006_1_2232 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2293 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_432 A H) (ec27162_7006_1_1527 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_856 ec27162_7006_1_913) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2034 A D κ H c B K S) (ec27162_7006_1_432 A H) (ec27162_7006_1_1527 A D κ H c B K S) ec27162_7006_1_856 ec27162_7006_1_913 (ec27162_7006_1_2041 A D κ H c B K S (ec27162_7006_1_315 A H) ec27162_7006_1_820 (nat_lit 2) (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_216 (ec27162_7006_1_315 A H) (ec27162_7006_1_1381 A D κ H c S) (ec27162_7006_1_2193 A D κ H c B K S))) (ec27162_7006_1_2180 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2393 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1372 ec27162_7006_1_1423) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2246 A D κ H c B K S (ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_934 (ec27162_7006_1_56 H) (ec27162_7006_1_2076 A D κ H c B K S) (ec27162_7006_1_2161 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2394 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1372 ec27162_7006_1_1423) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2393 A D κ H c B K S (ec27162_7006_1_75 H)

omit g in
theorem ec27162_7006_1_2422 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1698) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1698 Bool.false (nat_lit 12799) (ec27162_7006_1_2394 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2449 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1637 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1706 ec27162_7006_1_1637) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1706 ec27162_7006_1_1637 Bool.false Bool.false (ec27162_7006_1_2422 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2506 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1151 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_655) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_655 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1825 H B K) (ec27162_7006_1_2490 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2510 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1125 B K) (ec27162_7006_1_1017 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1383 ec27162_7006_1_1358) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S (ec27162_7006_1_1125 B K) (ec27162_7006_1_1017 B K) ec27162_7006_1_1383 ec27162_7006_1_1358 (ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_884 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2055 A D κ H c B K S) (ec27162_7006_1_2196 A D κ H c B K S)) (ec27162_7006_1_2265 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2541 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_542) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_542 (ec27162_7006_1_47 K) (ec27162_7006_1_1558 H K) (ec27162_7006_1_2528 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2555 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_448) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_448 ec27162_7006_1_97 (ec27162_7006_1_1473 H K) (ec27162_7006_1_2539 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2557 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) ec27162_7006_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_448) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_448 ec27162_7006_1_97 (ec27162_7006_1_1473 H K) (ec27162_7006_1_2539 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2575 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_175 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_335) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_335 (ec27162_7006_1_175 K) (ec27162_7006_1_1379 H K) (ec27162_7006_1_2556 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2597 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_198) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_198 ec27162_7006_1_740 (ec27162_7006_1_1026 H K) (ec27162_7006_1_2576 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2614 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_136) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_136 ec27162_7006_1_86 (ec27162_7006_1_876 H K) (ec27162_7006_1_2595 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2616 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) ec27162_7006_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_136) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_136 ec27162_7006_1_86 (ec27162_7006_1_876 H K) (ec27162_7006_1_2595 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2635 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_0 ec27162_7006_1_414 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_0 (ec27162_7006_1_596 H K) ec27162_7006_1_414 (ec27162_7006_1_2615 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2648 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1102916)) (ec27162_7006_1_2635 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2649 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1102916)) (ec27162_7006_1_2635 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2961 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) (ec27162_7006_1_753 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_2128 H K

omit g in
theorem ec27162_7006_1_2969 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_526 (ec27162_7006_1_1725 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1990 H K

omit g in
theorem ec27162_7006_1_2990 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2991 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2124 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3004 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3023 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3031 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3040 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1593 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_2146 A D κ H c B K S g (ec27162_7006_1_3039 A D κ H c B K S h)

omit g in
theorem ec27162_7006_1_3041 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_1602 A D κ H c B K S (ec27162_7006_1_3039 A D κ H c B K S h) (ec27162_7006_1_2137 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_3042 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_1595 A D κ H c B K S (ec27162_7006_1_3040 A D κ H c B K S g h)

omit g in
theorem ec27162_7006_1_3043 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_1537 A D κ H c B K S (ec27162_7006_1_1996 A D κ H c B K S g (ec27162_7006_1_3040 A D κ H c B K S g h))

omit g in
theorem ec27162_7006_1_3046 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2982 A D κ H c S

omit g in
theorem ec27162_7006_1_3065 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2991 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3088 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_526 (ec27162_7006_1_1725 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_2969 H K

omit g in
theorem ec27162_7006_1_3095 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) (ec27162_7006_1_753 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_2961 H K

omit g in
theorem ec27162_7006_1_3113 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3023 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3115 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2990 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3128 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3004 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3129 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3031 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3141 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3041 A D κ H c B K S g h

omit g in
theorem ec27162_7006_1_3142 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3043 A D κ H c B K S g h

omit g in
theorem ec27162_7006_1_3143 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3042 A D κ H c B K S g h

omit g in
theorem ec27162_7006_1_3155 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3142 A D κ H c B K S g h

omit g in
theorem ec27162_7006_1_3156 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3116 A D κ H c B K S) (ec27162_7006_1_3098 A H) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3144 A H) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3116 A D κ H c B K S) (ec27162_7006_1_3098 A H)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S) (Nat.add ec27162_7006_1_443 ec27162_7006_1_694) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3144 A H) (nat_lit 0) (ec27162_7006_1_182 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_3152 A D κ H c B K S)) (ec27162_7006_1_3148 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_3144 A H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_3151 A D κ H c B K S)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_3152 A D κ H c B K S) ec27162_7006_1_443 ec27162_7006_1_694 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_3152 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3154 A D κ H c B K S) (nat_lit 0) ec27162_7006_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_3152 A D κ H c B K S)) (ec27162_7006_1_3147 A D κ H c B K S ec27162_7006_1_27 (ec27162_7006_1_3154 A D κ H c B K S) (ec27162_7006_1_3146 A H) (ec27162_7006_1_3150 A D κ H c B K S)) (ec27162_7006_1_3155 A D κ H c B K S g h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_3152 A D κ H c B K S) (ec27162_7006_1_3154 A D κ H c B K S) (ec27162_7006_1_3098 A H) ec27162_7006_1_361 ec27162_7006_1_325 (ec27162_7006_1_3148 A D κ H c B K S ec27162_7006_1_27 (ec27162_7006_1_3154 A D κ H c B K S) (ec27162_7006_1_3146 A H) (ec27162_7006_1_3150 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_3152 A D κ H c B K S) (ec27162_7006_1_3144 A H) ec27162_7006_1_210 (nat_lit 2) (ec27162_7006_1_3147 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_3144 A H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_3151 A D κ H c B K S))) h_1))

omit g in
theorem ec27162_7006_1_3161 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_526 (ec27162_7006_1_1725 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_3088 H K

omit g in
theorem ec27162_7006_1_3164 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) (ec27162_7006_1_753 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_3095 H K

omit g in
theorem ec27162_7006_1_3188 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3128 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3197 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3113 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3200 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3129 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3204 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3115 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3207 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3141 A D κ H c B K S g h

omit g in
theorem ec27162_7006_1_3208 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_3143 A D κ H c B K S g h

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

@[reducible] noncomputable def ec74239_1547_1_197 :
    Nat :=
  Nat.mul (nat_lit 205275) ec74239_1547_1_151

@[reducible] noncomputable def ec74239_1547_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_254

@[reducible] noncomputable def ec74239_1547_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_255

@[reducible] noncomputable def ec74239_1547_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_264

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


