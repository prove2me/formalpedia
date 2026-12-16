-- Prove2me | Definitions.hex_75.hex_ea.Def_OAIQ844VE197
-- name    : OAIQ844VE197
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:29:05.395338+00:00
-- url     : https://prove2.me/theorems/75ea217c-0863-5034-a4c6-9afaa666342b
-- title:
--   Definitions bundle OAIQ844VE197 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 623 declarations of OpenAI's Lean: 344 definitions and 279 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1097`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1448`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1456`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_389`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_395`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_458`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_464`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_544`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_564`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_593`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_622`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_626`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_638`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_659`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_670`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_678`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_687`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_713`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_717`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_754`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_757`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_795`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_841`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_847`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_880`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_916`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_919`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_10`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_2`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_28`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_67` and 304 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE146`, `OAIQ844VE173`, `OAIQ844VE177`, `OAIQ844VE178`, `OAIQ844VE179` and `OAIQ844VE181` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE210`, `OAIQ844VE211`, `OAIQ844VE212` and `OAIQ844VE213`.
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_53.hex_6d.Def_OAIQ844VE146
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_28.hex_52.Def_OAIQ844VE177
import Definitions.hex_c3.hex_3b.Def_OAIQ844VE178
import Definitions.hex_9a.hex_1d.Def_OAIQ844VE179
import Definitions.hex_30.hex_1b.Def_OAIQ844VE181

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Setup

include g

lemma gap' : A ≤ B / 100 :=
  (le_mul_of_one_le_left g.Apos.le (le_add_of_nonneg_right g.cut_nonneg)).trans g.gap

end Setup

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_227 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec27162_7006_1_131

omit g in
theorem ec27162_7006_1_250 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_131) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8) ec27162_7006_1_131 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec27162_7006_1_131

omit g in
theorem ec27162_7006_1_251 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Ne.{1} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.d A D κ H c S)) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.hd A D κ H c S

omit g in
theorem ec27162_7006_1_299 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_211) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_211 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec27162_7006_1_211

omit g in
theorem ec27162_7006_1_322 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_211) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_211 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec27162_7006_1_211

omit g in
theorem ec27162_7006_1_333 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_211), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 s ec27162_7006_1_211 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec27162_7006_1_211

omit g in
theorem ec27162_7006_1_339 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_211) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec27162_7006_1_211

omit g in
theorem ec27162_7006_1_341 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_211) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec27162_7006_1_211 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec27162_7006_1_211

omit g in
theorem ec27162_7006_1_358 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec27162_7006_1_223 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_389 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_323

omit g in
@[reducible] noncomputable def ec27162_7006_1_395 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_323

omit g in
theorem ec27162_7006_1_449 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_323) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_323 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26532) ec27162_7006_1_323

omit g in
@[reducible] noncomputable def ec27162_7006_1_458 :
    Nat :=
  ec27162_7006_1_389 (nat_lit 1)

omit g in
theorem ec27162_7006_1_460 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_323) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 26532) ec27162_7006_1_323 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26532) ec27162_7006_1_323

omit g in
theorem ec27162_7006_1_461 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_323), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 s ec27162_7006_1_323 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26532) ec27162_7006_1_323

omit g in
@[reducible] noncomputable def ec27162_7006_1_464 :
    Nat :=
  ec27162_7006_1_395 (nat_lit 1)

omit g in
theorem ec27162_7006_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_323) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_323 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26532) ec27162_7006_1_323

omit g in
theorem ec27162_7006_1_488 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_323) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26532) ec27162_7006_1_323

omit g in
@[reducible] noncomputable def ec27162_7006_1_544 :
    Nat :=
  ec27162_7006_1_389 ec27162_7006_1_22

omit g in
@[reducible] noncomputable def ec27162_7006_1_547 :
    Nat :=
  ec27162_7006_1_395 ec27162_7006_1_22

omit g in
@[reducible] noncomputable def ec27162_7006_1_557 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_458

omit g in
@[reducible] noncomputable def ec27162_7006_1_564 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_464

omit g in
@[reducible] noncomputable def ec27162_7006_1_593 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_564

omit g in
@[reducible] noncomputable def ec27162_7006_1_622 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_544

omit g in
@[reducible] noncomputable def ec27162_7006_1_626 :
    Nat :=
  ec27162_7006_1_389 ec27162_7006_1_121

omit g in
@[reducible] noncomputable def ec27162_7006_1_638 :
    Nat :=
  ec27162_7006_1_395 ec27162_7006_1_121

omit g in
@[reducible] noncomputable def ec27162_7006_1_659 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_626

omit g in
@[reducible] noncomputable def ec27162_7006_1_670 :
    Nat :=
  ec27162_7006_1_389 ec27162_7006_1_194

omit g in
@[reducible] noncomputable def ec27162_7006_1_678 :
    Nat :=
  ec27162_7006_1_395 ec27162_7006_1_194

omit g in
theorem ec27162_7006_1_686 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_662 A D κ H c S) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_662 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_7006_1_662 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_687 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_678

omit g in
@[reducible] noncomputable def ec27162_7006_1_713 :
    Nat :=
  ec27162_7006_1_687 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_717 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_670

omit g in
theorem ec27162_7006_1_720 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_662 A D κ H c S) (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_662 A D κ H c S)) (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_662 A D κ H c S) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S)) (ec27162_7006_1_662 A D κ H c S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_662 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_662 A D κ H c S))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S)))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.false (ec27162_7006_1_662 A D κ H c S)).2

omit g in
theorem ec27162_7006_1_729 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_662 A D κ H c S)) (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_662 A D κ H c S) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S)) (ec27162_7006_1_662 A D κ H c S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_662 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_662 A D κ H c S))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@abs.{0} Real Real.lattice Real.instAddGroup (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (ec27162_7006_1_720 A D κ H c S).2

omit g in
@[reducible] noncomputable def ec27162_7006_1_754 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_713

omit g in
@[reducible] noncomputable def ec27162_7006_1_757 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_717

omit g in
@[reducible] noncomputable def ec27162_7006_1_795 :
    Nat :=
  Nat.add ec27162_7006_1_492 ec27162_7006_1_554

omit g in
@[reducible] noncomputable def ec27162_7006_1_841 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_795

omit g in
@[reducible] noncomputable def ec27162_7006_1_847 :
    Nat :=
  ec27162_7006_1_593 ec27162_7006_1_622

omit g in
@[reducible] noncomputable def ec27162_7006_1_880 :
    Nat :=
  ec27162_7006_1_593 ec27162_7006_1_659

omit g in
@[reducible] noncomputable def ec27162_7006_1_916 :
    Nat :=
  Nat.add ec27162_7006_1_626 ec27162_7006_1_670

omit g in
@[reducible] noncomputable def ec27162_7006_1_919 :
    Nat :=
  ec27162_7006_1_687 ec27162_7006_1_638

omit g in
theorem ec27162_7006_1_1005 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 ec27162_7006_1_236 ec27162_7006_1_886 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886

omit g in
theorem ec27162_7006_1_1013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 ec27162_7006_1_226 ec27162_7006_1_892 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892

omit g in
@[reducible] noncomputable def ec27162_7006_1_1097 :
    Nat :=
  Nat.add ec27162_7006_1_547 ec27162_7006_1_916

omit g in
@[reducible] noncomputable def ec27162_7006_1_1111 :
    Nat :=
  Nat.add ec27162_7006_1_919 ec27162_7006_1_544

omit g in
@[reducible] noncomputable def ec27162_7006_1_1145 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_1111

omit g in
@[reducible] noncomputable def ec27162_7006_1_1149 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_1097

omit g in
@[reducible] noncomputable def ec27162_7006_1_1448 :
    Nat :=
  Nat.add ec27162_7006_1_847 ec27162_7006_1_1149

omit g in
@[reducible] noncomputable def ec27162_7006_1_1456 :
    Nat :=
  Nat.add ec27162_7006_1_880 ec27162_7006_1_1145

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

theorem ec26791_1964_1_127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add ec26791_1964_1_89 ec26791_1964_1_50) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_111 g ec26791_1964_1_89 ec26791_1964_1_50 Bool.true Bool.true (ec26791_1964_1_110 g ec26791_1964_1_88 Bool.true (nat_lit 24) (ec26791_1964_1_108 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_1964_1_7 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_22) ec26791_1964_1_61 ec26791_1964_1_66 (ec26791_1964_1_107 g (ec26791_1964_1_7 g) ec26791_1964_1_58 (nat_lit 65536) (ec26791_1964_1_104 g ec26791_1964_1_32 (ec26791_1964_1_7 g) (ec26791_1964_1_96 g) (ec26791_1964_1_116 g))) (ec26791_1964_1_109 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_22 ec26791_1964_1_49 ec26791_1964_1_44 (ec26791_1964_1_121 g) (ec26791_1964_1_125 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1964_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 (Nat.add ec26791_1964_1_30 ec26791_1964_1_39) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1964_1_64 (nat_lit 0) (ec26791_1964_1_16 ec26791_1964_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_1964_1_78) (ec26791_1964_1_80 ec26791_1964_1_4 ec26791_1964_1_64 ec26791_1964_1_28 ec26791_1964_1_81) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1964_1_78 ec26791_1964_1_30 ec26791_1964_1_39 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1964_1_78 ec26791_1964_1_25 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_1964_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1964_1_17 (nat_lit 0) ec26791_1964_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_1964_1_78) (ec26791_1964_1_79 (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1964_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1964_1_78 ec26791_1964_1_21 ec26791_1964_1_64 ec26791_1964_1_26 ec26791_1964_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1964_1_78 ec26791_1964_1_17 ec26791_1964_1_20 (nat_lit 10000000000) (ec26791_1964_1_80 (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1964_1_100)) (ec26791_1964_1_79 ec26791_1964_1_4 ec26791_1964_1_64 ec26791_1964_1_28 ec26791_1964_1_81) ec26791_1964_1_86))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g)))))) (ec26791_1964_1_110 g ec26791_1964_1_46 Bool.true (nat_lit 10737417972793916415) (ec26791_1964_1_108 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1964_1_17 (nat_lit 0) ec26791_1964_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_1964_1_101 g)) (ec26791_1964_1_124 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec26791_1964_1_128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) ec26791_1964_1_93 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add ec26791_1964_1_94 ec26791_1964_1_93) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_111 g ec26791_1964_1_94 ec26791_1964_1_93 Bool.true Bool.false (ec26791_1964_1_127 g)

theorem ec26791_1964_1_129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add ec26791_1964_1_94 ec26791_1964_1_93) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_128 g (ec26791_1964_1_126 g)

theorem ec26791_1964_1_130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) ec26791_1964_1_115 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add ec26791_1964_1_113 ec26791_1964_1_115) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_111 g ec26791_1964_1_113 ec26791_1964_1_115 Bool.true Bool.true (ec26791_1964_1_129 g)

theorem ec26791_1964_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec26791_1964_1_38 g) (ec26791_1964_1_6 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec26791_1964_1_38 g) (ec26791_1964_1_6 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) (Nat.add ec26791_1964_1_113 ec26791_1964_1_115) (ec26791_1964_1_130 g (ec26791_1964_1_111 g ec26791_1964_1_95 ec26791_1964_1_114 Bool.false Bool.true (ec26791_1964_1_111 g ec26791_1964_1_75 ec26791_1964_1_85 Bool.false Bool.false (ec26791_1964_1_110 g ec26791_1964_1_73 Bool.false (nat_lit 16383) (ec26791_1964_1_106 g (ec26791_1964_1_2 g) (ec26791_1964_1_15 g) ec26791_1964_1_54 ec26791_1964_1_51 (ec26791_1964_1_104 g ec26791_1964_1_24 (ec26791_1964_1_2 g) (ec26791_1964_1_87 g) (ec26791_1964_1_118 g)) (ec26791_1964_1_102 g ec26791_1964_1_19 (ec26791_1964_1_15 g) (ec26791_1964_1_83 g) (ec26791_1964_1_119 g)) (ec26791_1964_1_8 g).2)) (ec26791_1964_1_110 g ec26791_1964_1_84 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec26791_1964_1_101 g) (ec26791_1964_1_42 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_1964_1_7 g)) ec26791_1964_1_56 ec26791_1964_1_59 (ec26791_1964_1_104 g ec26791_1964_1_27 (ec26791_1964_1_42 g) (ec26791_1964_1_92 g) (ec26791_1964_1_117 g)) (ec26791_1964_1_112 g (ec26791_1964_1_7 g) ec26791_1964_1_57 (nat_lit 100) (ec26791_1964_1_102 g ec26791_1964_1_32 (ec26791_1964_1_7 g) (ec26791_1964_1_96 g) (ec26791_1964_1_116 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_10 (@Eq.refl.{1} Bool Bool.true)).2.2.1))) (ec26791_1964_1_111 g ec26791_1964_1_82 ec26791_1964_1_98 Bool.false Bool.true (ec26791_1964_1_110 g ec26791_1964_1_76 Bool.false (nat_lit 1073741823) (ec26791_1964_1_106 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec26791_1964_1_11 g) ec26791_1964_1_48 ec26791_1964_1_62 (ec26791_1964_1_104 g ec26791_1964_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_72 (ec26791_1964_1_120 g)) (ec26791_1964_1_102 g ec26791_1964_1_33 (ec26791_1964_1_11 g) (ec26791_1964_1_97 g) (ec26791_1964_1_105 g)) (ec26791_1964_1_5 g).2)) (ec26791_1964_1_111 g ec26791_1964_1_77 ec26791_1964_1_91 Bool.true Bool.true (ec26791_1964_1_110 g ec26791_1964_1_74 Bool.true (nat_lit 16383) (ec26791_1964_1_108 g (ec26791_1964_1_15 g) (ec26791_1964_1_42 g) ec26791_1964_1_52 ec26791_1964_1_55 (ec26791_1964_1_104 g ec26791_1964_1_19 (ec26791_1964_1_15 g) (ec26791_1964_1_83 g) (ec26791_1964_1_119 g)) (ec26791_1964_1_102 g ec26791_1964_1_27 (ec26791_1964_1_42 g) (ec26791_1964_1_92 g) (ec26791_1964_1_117 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec26791_1964_1_6 g) (ec26791_1964_1_38 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec26791_1964_1_38 g) (ec26791_1964_1_6 g) h) (ec26791_1964_1_8 g).1))) (ec26791_1964_1_110 g ec26791_1964_1_90 Bool.true (nat_lit 16383) (ec26791_1964_1_108 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_1964_1_11 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_1964_1_2 g) ec26791_1964_1_22) ec26791_1964_1_63 ec26791_1964_1_70 (ec26791_1964_1_107 g (ec26791_1964_1_11 g) ec26791_1964_1_60 (nat_lit 65536) (ec26791_1964_1_104 g ec26791_1964_1_33 (ec26791_1964_1_11 g) (ec26791_1964_1_97 g) (ec26791_1964_1_105 g))) (ec26791_1964_1_109 g (ec26791_1964_1_2 g) ec26791_1964_1_22 ec26791_1964_1_53 ec26791_1964_1_44 (ec26791_1964_1_102 g ec26791_1964_1_24 (ec26791_1964_1_2 g) (ec26791_1964_1_87 g) (ec26791_1964_1_118 g)) (ec26791_1964_1_125 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec26791_1964_1_2 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_1964_1_2 g) (ec26791_1964_1_5 g).1)))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma R_big : g.K ^ 100 ≤ g.R := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec26791_1964_1_38 g) (ec26791_1964_1_6 g)) (ec26791_1964_1_131 g))

theorem ec26791_2035_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) (Nat.add ec26791_2035_1_372 ec26791_2035_1_301) (ec26791_2035_1_362 g ec26791_2035_1_372 ec26791_2035_1_301 Bool.true Bool.true (ec26791_2035_1_362 g ec26791_2035_1_263 ec26791_2035_1_253 Bool.true Bool.false (ec26791_2035_1_363 g ec26791_2035_1_250 Bool.true (nat_lit 15) (ec26791_2035_1_368 g (ec26791_2035_1_41 g) ec26791_2035_1_65 ec26791_2035_1_210 ec26791_2035_1_134 (ec26791_2035_1_367 g (ec26791_2035_1_16 g) ec26791_2035_1_174 (nat_lit 128) (ec26791_2035_1_343 g ec26791_2035_1_29 (ec26791_2035_1_16 g) (ec26791_2035_1_280 g) (ec26791_2035_1_350 g))) (ec26791_2035_1_356 g ec26791_2035_1_40 ec26791_2035_1_115 (nat_lit 4255) (ec26791_2035_1_438 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) (Nat.add ec26791_2035_1_236 ec26791_2035_1_254) (ec26791_2035_1_41 g) ec26791_2035_1_65 (Nat.mul (nat_lit 128) ec26791_2035_1_193) ec26791_2035_1_144 (ec26791_2035_1_405 g (ec26791_2035_1_16 g) ec26791_2035_1_193 (nat_lit 128) (ec26791_2035_1_396 g ec26791_2035_1_23 (ec26791_2035_1_16 g) ec26791_2035_1_313 (ec26791_2035_1_393 g))) (ec26791_2035_1_403 g ec26791_2035_1_40 ec26791_2035_1_111 (nat_lit 4255) (ec26791_2035_1_384 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_2035_1_439 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec26791_2035_1_453 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2035_1_388 g) ec26791_2035_1_238 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2035_1_388 g) (ec26791_2035_1_16 g) ec26791_2035_1_282 ec26791_2035_1_184 ec26791_2035_1_124 (ec26791_2035_1_384 g ec26791_2035_1_23 (ec26791_2035_1_16 g) ec26791_2035_1_313 (ec26791_2035_1_393 g)) (ec26791_2035_1_396 g ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 (ec26791_2035_1_425 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2035_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2035_1_220 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2035_1_445 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g))))))))) (ec26791_2035_1_462 g)) (ec26791_2035_1_362 g ec26791_2035_1_195 ec26791_2035_1_255 Bool.true Bool.false (ec26791_2035_1_363 g ec26791_2035_1_141 Bool.true (nat_lit 6731919) (ec26791_2035_1_368 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2035_1_40 (nat_lit 0) ec26791_2035_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2035_1_354 g)) (ec26791_2035_1_438 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_2035_1_363 g ec26791_2035_1_235 Bool.false (nat_lit 2047) (ec26791_2035_1_357 g (ec26791_2035_1_229 g) (ec26791_2035_1_16 g) ec26791_2035_1_162 ec26791_2035_1_178 (ec26791_2035_1_343 g ec26791_2035_1_5 (ec26791_2035_1_229 g) ec26791_2035_1_135 (ec26791_2035_1_420 g)) (ec26791_2035_1_351 g ec26791_2035_1_29 (ec26791_2035_1_16 g) (ec26791_2035_1_280 g) (ec26791_2035_1_350 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_2035_1_220 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g) (ec26791_2035_1_445 g)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma R_large : 10 ^ 10 ≤ g.R := by exact (@Classical.byContradiction (@LE.le Real Real.instLE ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (ec26791_2035_1_463 g))

theorem ec26791_2104_1_128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_56 ec26791_2104_1_70) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_113 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2104_1_5 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_19) ec26791_2104_1_56 ec26791_2104_1_70 (ec26791_2104_1_114 g (ec26791_2104_1_5 g) ec26791_2104_1_54 (nat_lit 65536) (ec26791_2104_1_108 g ec26791_2104_1_23 (ec26791_2104_1_5 g) (ec26791_2104_1_94 g) (ec26791_2104_1_121 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_2104_1_109 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_19 ec26791_2104_1_48 ec26791_2104_1_47 (ec26791_2104_1_125 g) (ec26791_2104_1_116 g ec26791_2104_1_13 ec26791_2104_1_38 (nat_lit 1048576) (ec26791_2104_1_127 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2104_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 (Nat.add ec26791_2104_1_28 ec26791_2104_1_39) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2104_1_68 (nat_lit 0) (ec26791_2104_1_12 ec26791_2104_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_2104_1_84) (ec26791_2104_1_83 ec26791_2104_1_2 ec26791_2104_1_68 ec26791_2104_1_27 ec26791_2104_1_82) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2104_1_84 ec26791_2104_1_28 ec26791_2104_1_39 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2104_1_84 ec26791_2104_1_20 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_2104_1_84 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2104_1_13 (nat_lit 0) ec26791_2104_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_2104_1_84) (ec26791_2104_1_80 (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2104_1_101) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2104_1_84 ec26791_2104_1_18 ec26791_2104_1_68 ec26791_2104_1_22 ec26791_2104_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2104_1_84 ec26791_2104_1_13 ec26791_2104_1_15 (nat_lit 10000000000) (ec26791_2104_1_83 (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2104_1_101)) (ec26791_2104_1_80 ec26791_2104_1_2 ec26791_2104_1_68 ec26791_2104_1_27 ec26791_2104_1_82) ec26791_2104_1_92))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g))))

theorem ec26791_2104_1_129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.mul (Nat.succ (nat_lit 24)) ec26791_2104_1_91) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_115 g ec26791_2104_1_91 Bool.true (nat_lit 24) (ec26791_2104_1_128 g)

theorem ec26791_2104_1_130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) ec26791_2104_1_50 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_93 ec26791_2104_1_50) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_117 g ec26791_2104_1_93 ec26791_2104_1_50 Bool.true Bool.true (ec26791_2104_1_129 g)

theorem ec26791_2104_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_73 ec26791_2104_1_72) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_117 g ec26791_2104_1_73 ec26791_2104_1_72 Bool.false Bool.false (ec26791_2104_1_115 g ec26791_2104_1_71 Bool.false (nat_lit 16358) (ec26791_2104_1_111 g ec26791_2104_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_45 ec26791_2104_1_48 (ec26791_2104_1_108 g ec26791_2104_1_1 ec26791_2104_1_68 ec26791_2104_1_24 (ec26791_2104_1_124 g)) (ec26791_2104_1_125 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g))) (ec26791_2104_1_115 g ec26791_2104_1_69 Bool.false (nat_lit 16358) (ec26791_2104_1_112 g ec26791_2104_1_18 ec26791_2104_1_68 ec26791_2104_1_43 ec26791_2104_1_42 (ec26791_2104_1_114 g ec26791_2104_1_13 ec26791_2104_1_41 (nat_lit 10000000000) (ec26791_2104_1_108 g (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 654360006946716)) (ec26791_2104_1_126 g))) (ec26791_2104_1_106 g ec26791_2104_1_1 ec26791_2104_1_68 ec26791_2104_1_24 (ec26791_2104_1_124 g)) ec26791_2104_1_92))

theorem ec26791_2104_1_132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_93 ec26791_2104_1_50) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_130 g (ec26791_2104_1_115 g ec26791_2104_1_44 Bool.true (nat_lit 163589973785599) (ec26791_2104_1_113 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2104_1_13 (nat_lit 0) ec26791_2104_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2104_1_109 g)) (ec26791_2104_1_127 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec26791_2104_1_133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) ec26791_2104_1_95 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_96 ec26791_2104_1_95) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_117 g ec26791_2104_1_96 ec26791_2104_1_95 Bool.true Bool.false (ec26791_2104_1_132 g)

theorem ec26791_2104_1_134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_96 ec26791_2104_1_95) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_133 g (ec26791_2104_1_131 g)

theorem ec26791_2104_1_135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) ec26791_2104_1_118 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add ec26791_2104_1_104 ec26791_2104_1_118) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_117 g ec26791_2104_1_104 ec26791_2104_1_118 Bool.true Bool.true (ec26791_2104_1_134 g)

theorem ec26791_2104_1_136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec26791_2104_1_40 g) (ec26791_2104_1_63 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec26791_2104_1_40 g) (ec26791_2104_1_63 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) (Nat.add ec26791_2104_1_104 ec26791_2104_1_118) (ec26791_2104_1_135 g (ec26791_2104_1_117 g ec26791_2104_1_99 ec26791_2104_1_103 Bool.false Bool.true (ec26791_2104_1_117 g ec26791_2104_1_90 ec26791_2104_1_78 Bool.false Bool.false (ec26791_2104_1_115 g ec26791_2104_1_88 Bool.false (nat_lit 16383) (ec26791_2104_1_112 g (ec26791_2104_1_67 g) (ec26791_2104_1_66 g) ec26791_2104_1_57 ec26791_2104_1_64 (ec26791_2104_1_108 g ec26791_2104_1_26 (ec26791_2104_1_67 g) (ec26791_2104_1_97 g) (ec26791_2104_1_120 g)) (ec26791_2104_1_106 g ec26791_2104_1_32 (ec26791_2104_1_66 g) (ec26791_2104_1_102 g) (ec26791_2104_1_110 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec26791_2104_1_63 g) (ec26791_2104_1_60 g) (ec26791_2104_1_33 g)))) (ec26791_2104_1_115 g ec26791_2104_1_77 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec26791_2104_1_109 g) (ec26791_2104_1_46 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2104_1_5 g)) ec26791_2104_1_52 ec26791_2104_1_58 (ec26791_2104_1_108 g ec26791_2104_1_16 (ec26791_2104_1_46 g) (ec26791_2104_1_85 g) (ec26791_2104_1_122 g)) (ec26791_2104_1_116 g (ec26791_2104_1_5 g) ec26791_2104_1_53 (nat_lit 100) (ec26791_2104_1_106 g ec26791_2104_1_23 (ec26791_2104_1_5 g) (ec26791_2104_1_94 g) (ec26791_2104_1_121 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_8 (@Eq.refl.{1} Bool Bool.true)).2.2.1))) (ec26791_2104_1_117 g ec26791_2104_1_89 ec26791_2104_1_98 Bool.false Bool.true (ec26791_2104_1_115 g ec26791_2104_1_86 Bool.false (nat_lit 16383) (ec26791_2104_1_112 g (ec26791_2104_1_31 g) (ec26791_2104_1_67 g) ec26791_2104_1_61 ec26791_2104_1_55 (ec26791_2104_1_108 g ec26791_2104_1_30 (ec26791_2104_1_31 g) (ec26791_2104_1_100 g) (ec26791_2104_1_119 g)) (ec26791_2104_1_106 g ec26791_2104_1_26 (ec26791_2104_1_67 g) (ec26791_2104_1_97 g) (ec26791_2104_1_120 g)) (ec26791_2104_1_59 g).2)) (ec26791_2104_1_117 g ec26791_2104_1_79 ec26791_2104_1_87 Bool.false Bool.true (ec26791_2104_1_115 g ec26791_2104_1_76 Bool.false (nat_lit 16383) (ec26791_2104_1_111 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2104_1_31 g) ec26791_2104_1_49 ec26791_2104_1_62 (ec26791_2104_1_108 g ec26791_2104_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_74 (ec26791_2104_1_123 g)) (ec26791_2104_1_106 g ec26791_2104_1_30 (ec26791_2104_1_31 g) (ec26791_2104_1_100 g) (ec26791_2104_1_119 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)).1)) (ec26791_2104_1_115 g ec26791_2104_1_81 Bool.true (nat_lit 16383) (ec26791_2104_1_113 g (ec26791_2104_1_66 g) (ec26791_2104_1_46 g) ec26791_2104_1_65 ec26791_2104_1_51 (ec26791_2104_1_108 g ec26791_2104_1_32 (ec26791_2104_1_66 g) (ec26791_2104_1_102 g) (ec26791_2104_1_110 g)) (ec26791_2104_1_106 g ec26791_2104_1_16 (ec26791_2104_1_46 g) (ec26791_2104_1_85 g) (ec26791_2104_1_122 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec26791_2104_1_63 g) (ec26791_2104_1_40 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec26791_2104_1_40 g) (ec26791_2104_1_63 g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2104_1_60 g) (ec26791_2104_1_63 g) (ec26791_2104_1_59 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec26791_2104_1_63 g) (ec26791_2104_1_60 g) (ec26791_2104_1_33 g)))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma Q_big : g.R ^ 100 ≤ g.Q := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec26791_2104_1_40 g) (ec26791_2104_1_63 g)) (ec26791_2104_1_136 g))

lemma n_big : g.R ^ 100 ≤ g.scale.n := by
  rw [g.scale_n]
  exact g.Q_big.trans (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma n_lo : exp g.K ≤ g.scale.n :=
  (show exp g.K ≤ g.R ^ 100 by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec26791_2342_1_1 g) (ec26791_2342_1_26 g)) (ec26791_2342_1_104 g))).trans g.n_big

lemma size_big : g.R ^ 100 ≤ g.size := g.n_big.trans g.n_le

theorem ec26791_2686_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_2686_1_168 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g))

theorem ec26791_2686_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_393 g) (Nat.add ec26791_2686_1_243 ec26791_2686_1_253) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_453 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2686_1_393 g) ec26791_2686_1_237 Bool.false (nat_lit 63) (ec26791_2686_1_406 g ec26791_2686_1_281 (ec26791_2686_1_18 g) ec26791_2686_1_177 ec26791_2686_1_146 (ec26791_2686_1_392 g ec26791_2686_1_29 ec26791_2686_1_281 (ec26791_2686_1_227 g) (ec26791_2686_1_402 g)) (ec26791_2686_1_400 g ec26791_2686_1_11 (ec26791_2686_1_18 g) ec26791_2686_1_148 (ec26791_2686_1_425 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g) ec26791_2686_1_444)))

theorem ec26791_2686_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2686_1_80 (ec26791_2686_1_40 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_109 (ec26791_2686_1_379 g) ec26791_2686_1_334 ec26791_2686_1_80 (ec26791_2686_1_40 g) ec26791_2686_1_144 ec26791_2686_1_190 (ec26791_2686_1_403 g ec26791_2686_1_42 ec26791_2686_1_96 (nat_lit 2125) (ec26791_2686_1_400 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_2686_1_436 g))) (ec26791_2686_1_408 g (ec26791_2686_1_18 g) ec26791_2686_1_139 (nat_lit 64) (ec26791_2686_1_392 g ec26791_2686_1_11 (ec26791_2686_1_18 g) ec26791_2686_1_148 (ec26791_2686_1_425 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2686_1_454 g)

theorem ec26791_2686_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) (Nat.add ec26791_2686_1_128 ec26791_2686_1_206) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2686_1_339 g) ec26791_2686_1_80 (ec26791_2686_1_40 g) ec26791_2686_1_128 ec26791_2686_1_206 (ec26791_2686_1_365 g ec26791_2686_1_42 ec26791_2686_1_117 (nat_lit 2125) (ec26791_2686_1_337 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_2686_1_432 g))) (ec26791_2686_1_366 g (ec26791_2686_1_18 g) ec26791_2686_1_170 (nat_lit 64) (ec26791_2686_1_344 g ec26791_2686_1_27 (ec26791_2686_1_18 g) (ec26791_2686_1_277 g) (ec26791_2686_1_338 g))) (ec26791_2686_1_455 g)

theorem ec26791_2686_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) (Nat.mul (Nat.succ (nat_lit 99)) ec26791_2686_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_367 g ec26791_2686_1_242 Bool.false (nat_lit 99) (ec26791_2686_1_456 g)

theorem ec26791_2686_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) ec26791_2686_1_262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) (Nat.add ec26791_2686_1_266 ec26791_2686_1_262) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2686_1_339 g) ec26791_2686_1_266 ec26791_2686_1_262 Bool.false Bool.false (ec26791_2686_1_457 g)

theorem ec26791_2686_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) (Nat.add ec26791_2686_1_266 ec26791_2686_1_262) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_458 g (ec26791_2686_1_367 g ec26791_2686_1_241 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2686_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2686_1_18 g)) (ec26791_2686_1_232 g) ec26791_2686_1_210 ec26791_2686_1_163 (ec26791_2686_1_365 g (ec26791_2686_1_18 g) ec26791_2686_1_184 (nat_lit 100) (ec26791_2686_1_337 g ec26791_2686_1_27 (ec26791_2686_1_18 g) (ec26791_2686_1_277 g) (ec26791_2686_1_338 g))) (ec26791_2686_1_344 g ec26791_2686_1_1 (ec26791_2686_1_232 g) ec26791_2686_1_136 (ec26791_2686_1_419 g)) (ec26791_2686_1_168 g).2.1))

theorem ec26791_2686_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2686_1_70 (ec26791_2686_1_233 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) (Nat.add ec26791_2686_1_266 ec26791_2686_1_262) ec26791_2686_1_70 (ec26791_2686_1_233 g) (Nat.mul (nat_lit 53125) ec26791_2686_1_105) (Nat.mul (nat_lit 16) ec26791_2686_1_129) (ec26791_2686_1_366 g ec26791_2686_1_42 ec26791_2686_1_105 (nat_lit 53125) (ec26791_2686_1_344 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_2686_1_432 g))) (ec26791_2686_1_365 g (ec26791_2686_1_232 g) ec26791_2686_1_129 (nat_lit 16) (ec26791_2686_1_337 g ec26791_2686_1_1 (ec26791_2686_1_232 g) ec26791_2686_1_136 (ec26791_2686_1_419 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2686_1_459 g)

theorem ec26791_2686_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.add ec26791_2686_1_122 ec26791_2686_1_169) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_357 g ec26791_2686_1_70 (ec26791_2686_1_233 g) ec26791_2686_1_122 ec26791_2686_1_169 (ec26791_2686_1_359 g ec26791_2686_1_42 ec26791_2686_1_88 (nat_lit 53125) (ec26791_2686_1_343 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_2686_1_433 g))) (ec26791_2686_1_363 g (ec26791_2686_1_232 g) ec26791_2686_1_156 (nat_lit 16) (ec26791_2686_1_350 g ec26791_2686_1_5 (ec26791_2686_1_232 g) ec26791_2686_1_137 (ec26791_2686_1_420 g))) (ec26791_2686_1_460 g)

theorem ec26791_2686_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_2686_1_236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_364 g ec26791_2686_1_236 Bool.false (nat_lit 127) (ec26791_2686_1_461 g)

theorem ec26791_2686_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) (Nat.add ec26791_2686_1_372 ec26791_2686_1_300) (ec26791_2686_1_368 g ec26791_2686_1_372 ec26791_2686_1_300 Bool.true Bool.true (ec26791_2686_1_368 g ec26791_2686_1_264 ec26791_2686_1_252 Bool.true Bool.false (ec26791_2686_1_364 g ec26791_2686_1_250 Bool.true (nat_lit 15) (ec26791_2686_1_370 g (ec26791_2686_1_45 g) ec26791_2686_1_84 ec26791_2686_1_199 ec26791_2686_1_135 (ec26791_2686_1_359 g (ec26791_2686_1_16 g) ec26791_2686_1_182 (nat_lit 128) (ec26791_2686_1_343 g ec26791_2686_1_33 (ec26791_2686_1_16 g) (ec26791_2686_1_280 g) (ec26791_2686_1_345 g))) (ec26791_2686_1_363 g ec26791_2686_1_42 ec26791_2686_1_116 (nat_lit 4255) (ec26791_2686_1_439 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) ec26791_2686_1_327 (ec26791_2686_1_45 g) ec26791_2686_1_84 ec26791_2686_1_173 ec26791_2686_1_153 (ec26791_2686_1_407 g (ec26791_2686_1_16 g) ec26791_2686_1_145 (nat_lit 128) (ec26791_2686_1_394 g ec26791_2686_1_4 (ec26791_2686_1_16 g) ec26791_2686_1_149 (ec26791_2686_1_426 g))) (ec26791_2686_1_411 g ec26791_2686_1_42 ec26791_2686_1_114 (nat_lit 4255) (ec26791_2686_1_396 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_2686_1_435 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec26791_2686_1_452 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2686_1_384 g) ec26791_2686_1_238 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2686_1_384 g) (ec26791_2686_1_16 g) ec26791_2686_1_281 ec26791_2686_1_126 ec26791_2686_1_194 (ec26791_2686_1_396 g ec26791_2686_1_4 (ec26791_2686_1_16 g) ec26791_2686_1_149 (ec26791_2686_1_426 g)) (ec26791_2686_1_394 g ec26791_2686_1_20 ec26791_2686_1_281 (ec26791_2686_1_225 g) (ec26791_2686_1_391 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec26791_2686_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2686_1_218 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_2686_1_445 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_big g))))))))) (ec26791_2686_1_462 g)) (ec26791_2686_1_368 g ec26791_2686_1_196 ec26791_2686_1_254 Bool.true Bool.false (ec26791_2686_1_364 g ec26791_2686_1_142 Bool.true (nat_lit 6731919) (ec26791_2686_1_370 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2686_1_42 (nat_lit 0) ec26791_2686_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2686_1_346 g)) (ec26791_2686_1_439 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_2686_1_364 g ec26791_2686_1_239 Bool.false (nat_lit 2047) (ec26791_2686_1_357 g (ec26791_2686_1_232 g) (ec26791_2686_1_16 g) ec26791_2686_1_161 ec26791_2686_1_193 (ec26791_2686_1_343 g ec26791_2686_1_5 (ec26791_2686_1_232 g) ec26791_2686_1_137 (ec26791_2686_1_420 g)) (ec26791_2686_1_350 g ec26791_2686_1_33 (ec26791_2686_1_16 g) (ec26791_2686_1_280 g) (ec26791_2686_1_345 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_2686_1_218 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_big g) (ec26791_2686_1_445 g)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size_large : 10 ^ 10 ≤ g.size := by exact (@Classical.byContradiction (@LE.le Real Real.instLE ec26791_2686_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (ec26791_2686_1_463 g))

theorem ec26791_4107_1_133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_4107_1_31 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4107_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_132 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g))

theorem ec26791_4107_1_145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_88 ec26791_4107_1_89) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_88 ec26791_4107_1_89 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_83 Bool.false (nat_lit 12671) (ec26791_4107_1_121 g ec26791_4107_1_67 (ec26791_4107_1_8 g) ec26791_4107_1_57 ec26791_4107_1_54 (ec26791_4107_1_118 g ec26791_4107_1_23 ec26791_4107_1_67 (ec26791_4107_1_97 g) (ec26791_4107_1_136 g)) (ec26791_4107_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_4107_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g) ec26791_4107_1_132))) (ec26791_4107_1_122 g ec26791_4107_1_84 Bool.false (nat_lit 127) (ec26791_4107_1_121 g (ec26791_4107_1_40 g) (ec26791_4107_1_10 g) ec26791_4107_1_51 ec26791_4107_1_60 (ec26791_4107_1_118 g ec26791_4107_1_14 (ec26791_4107_1_40 g) ec26791_4107_1_66 (ec26791_4107_1_138 g)) (ec26791_4107_1_119 g ec26791_4107_1_27 (ec26791_4107_1_10 g) (ec26791_4107_1_104 g) (ec26791_4107_1_135 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_4107_1_37 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g) (ec26791_4107_1_133 g))))

theorem ec26791_4107_1_148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_96 ec26791_4107_1_105) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_96 ec26791_4107_1_105 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_95 Bool.false (nat_lit 494) (ec26791_4107_1_121 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_4107_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_4107_1_9) ec26791_4107_1_49 ec26791_4107_1_74 (ec26791_4107_1_123 g ec26791_4107_1_39 ec26791_4107_1_48 (nat_lit 594) (ec26791_4107_1_141 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_4107_1_117 g) ec26791_4107_1_9 ec26791_4107_1_71 (nat_lit 256) (ec26791_4107_1_119 g ec26791_4107_1_35 ec26791_4107_1_9 (ec26791_4107_1_114 g) (ec26791_4107_1_120 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec26791_4107_1_145 g)

theorem ec26791_4107_1_149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_127 ec26791_4107_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_146 g (ec26791_4107_1_148 g)

theorem ec26791_4107_1_150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) (Nat.add ec26791_4107_1_128 ec26791_4107_1_129) (ec26791_4107_1_125 g ec26791_4107_1_128 ec26791_4107_1_129 Bool.true Bool.false (ec26791_4107_1_125 g ec26791_4107_1_101 ec26791_4107_1_112 Bool.true Bool.false (ec26791_4107_1_125 g ec26791_4107_1_92 ec26791_4107_1_52 Bool.true Bool.true (ec26791_4107_1_122 g ec26791_4107_1_86 Bool.true (nat_lit 127) (ec26791_4107_1_124 g (ec26791_4107_1_10 g) (ec26791_4107_1_8 g) ec26791_4107_1_59 ec26791_4107_1_54 (ec26791_4107_1_118 g ec26791_4107_1_27 (ec26791_4107_1_10 g) (ec26791_4107_1_104 g) (ec26791_4107_1_135 g)) (ec26791_4107_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_4107_1_37 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_4107_1_133 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g))))) (ec26791_4107_1_122 g ec26791_4107_1_47 Bool.true (nat_lit 420749) (ec26791_4107_1_124 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4107_1_16 (nat_lit 0) ec26791_4107_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_4107_1_117 g)) (ec26791_4107_1_119 g (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4107_1_142 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec26791_4107_1_147 g)) (ec26791_4107_1_149 g)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma KR_order : g.K ≤ g.R := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (ec26791_4107_1_150 g))

theorem ec26791_4174_1_133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_4174_1_31 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4174_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_132 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g))

theorem ec26791_4174_1_145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_88 ec26791_4174_1_89) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_88 ec26791_4174_1_89 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_84 Bool.false (nat_lit 12671) (ec26791_4174_1_125 g ec26791_4174_1_67 (ec26791_4174_1_9 g) ec26791_4174_1_58 ec26791_4174_1_53 (ec26791_4174_1_120 g ec26791_4174_1_25 ec26791_4174_1_67 (ec26791_4174_1_97 g) (ec26791_4174_1_136 g)) (ec26791_4174_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_4174_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g) ec26791_4174_1_132))) (ec26791_4174_1_124 g ec26791_4174_1_83 Bool.false (nat_lit 127) (ec26791_4174_1_125 g (ec26791_4174_1_39 g) (ec26791_4174_1_10 g) ec26791_4174_1_49 ec26791_4174_1_60 (ec26791_4174_1_120 g ec26791_4174_1_14 (ec26791_4174_1_39 g) ec26791_4174_1_65 (ec26791_4174_1_138 g)) (ec26791_4174_1_119 g ec26791_4174_1_27 (ec26791_4174_1_10 g) (ec26791_4174_1_104 g) (ec26791_4174_1_135 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_4174_1_35 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_big g) (ec26791_4174_1_133 g))))

theorem ec26791_4174_1_148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_96 ec26791_4174_1_105) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_96 ec26791_4174_1_105 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_95 Bool.false (nat_lit 494) (ec26791_4174_1_125 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_4174_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_4174_1_8) ec26791_4174_1_51 ec26791_4174_1_74 (ec26791_4174_1_123 g ec26791_4174_1_40 ec26791_4174_1_46 (nat_lit 594) (ec26791_4174_1_141 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_4174_1_118 g) ec26791_4174_1_8 ec26791_4174_1_72 (nat_lit 256) (ec26791_4174_1_119 g ec26791_4174_1_36 ec26791_4174_1_8 (ec26791_4174_1_114 g) (ec26791_4174_1_117 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec26791_4174_1_145 g)

theorem ec26791_4174_1_149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_127 ec26791_4174_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_146 g (ec26791_4174_1_148 g)

theorem ec26791_4174_1_150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) (Nat.add ec26791_4174_1_128 ec26791_4174_1_129) (ec26791_4174_1_122 g ec26791_4174_1_128 ec26791_4174_1_129 Bool.true Bool.false (ec26791_4174_1_122 g ec26791_4174_1_101 ec26791_4174_1_112 Bool.true Bool.false (ec26791_4174_1_122 g ec26791_4174_1_92 ec26791_4174_1_52 Bool.true Bool.true (ec26791_4174_1_124 g ec26791_4174_1_86 Bool.true (nat_lit 127) (ec26791_4174_1_126 g (ec26791_4174_1_10 g) (ec26791_4174_1_9 g) ec26791_4174_1_59 ec26791_4174_1_53 (ec26791_4174_1_120 g ec26791_4174_1_27 (ec26791_4174_1_10 g) (ec26791_4174_1_104 g) (ec26791_4174_1_135 g)) (ec26791_4174_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_4174_1_35 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_4174_1_133 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_big g))))) (ec26791_4174_1_124 g ec26791_4174_1_47 Bool.true (nat_lit 420749) (ec26791_4174_1_126 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4174_1_18 (nat_lit 0) ec26791_4174_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_4174_1_118 g)) (ec26791_4174_1_119 g (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4174_1_142 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec26791_4174_1_147 g)) (ec26791_4174_1_149 g)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma R_size : g.R ≤ g.size := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (ec26791_4174_1_150 g))

lemma K_size : g.K ≤ g.size := g.KR_order.trans g.R_size

theorem ec26791_4298_1_95 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add ec26791_4298_1_46 ec26791_4298_1_56) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_82 g ec26791_4298_1_46 ec26791_4298_1_56 Bool.false Bool.false (ec26791_4298_1_81 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec26791_4298_1_22 ec26791_4298_1_27 (ec26791_4298_1_76 g ec26791_4298_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4298_1_10 (ec26791_4298_1_91 g)) (ec26791_4298_1_92 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_size g)) (ec26791_4298_1_83 g ec26791_4298_1_52 Bool.false (nat_lit 6553599998) (ec26791_4298_1_81 g ec26791_4298_1_45 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec26791_4298_1_31 ec26791_4298_1_27 (ec26791_4298_1_76 g ec26791_4298_1_7 ec26791_4298_1_45 (ec26791_4298_1_35 g) (ec26791_4298_1_89 g)) (ec26791_4298_1_92 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

@[reducible] noncomputable def ec56481_1975_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_46

@[reducible] noncomputable def ec56481_1975_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_46

@[reducible] noncomputable def ec56481_1975_1_66 :
    Nat :=
  ec56481_1975_1_62 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_68 :
    Nat :=
  ec56481_1975_1_59 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_69

@[reducible] noncomputable def ec56481_1975_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_75

@[reducible] noncomputable def ec56481_1975_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_69

@[reducible] noncomputable def ec56481_1975_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_67

@[reducible] noncomputable def ec56481_1975_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_67

@[reducible] noncomputable def ec56481_1975_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_75

@[reducible] noncomputable def ec56481_1975_1_87 :
    Nat :=
  Nat.mul (nat_lit 655359999998951424) ec56481_1975_1_68

@[reducible] noncomputable def ec56481_1975_1_88 :
    Nat :=
  ec56481_1975_1_84 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_89 :
    Nat :=
  ec56481_1975_1_81 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_92 :
    Nat :=
  ec56481_1975_1_78 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_93 :
    Nat :=
  ec56481_1975_1_76 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_98 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1975_1_66

@[reducible] noncomputable def ec56481_1975_1_99 :
    Nat :=
  ec56481_1975_1_82 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_102 :
    Nat :=
  ec56481_1975_1_62 ec56481_1975_1_8

@[reducible] noncomputable def ec56481_1975_1_103 :
    Nat :=
  ec56481_1975_1_85 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_106 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1975_1_93

@[reducible] noncomputable def ec56481_1975_1_107 :
    Nat :=
  ec56481_1975_1_78 ec56481_1975_1_16

@[reducible] noncomputable def ec56481_1975_1_108 :
    Nat :=
  ec56481_1975_1_76 ec56481_1975_1_3

@[reducible] noncomputable def ec56481_1975_1_109 :
    Nat :=
  ec56481_1975_1_81 ec56481_1975_1_3

@[reducible] noncomputable def ec56481_1975_1_111 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec56481_1975_1_88

@[reducible] noncomputable def ec56481_1975_1_113 :
    Nat :=
  ec56481_1975_1_84 ec56481_1975_1_29

@[reducible] noncomputable def ec56481_1975_1_118 :
    Nat :=
  Nat.mul (nat_lit 10000000000000) ec56481_1975_1_99

@[reducible] noncomputable def ec56481_1975_1_123 :
    Nat :=
  ec56481_1975_1_85 ec56481_1975_1_16

@[reducible] noncomputable def ec56481_1975_1_132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999998951422)) ec56481_1975_1_98

@[reducible] noncomputable def ec56481_1975_1_133 :
    Nat :=
  Nat.mul (nat_lit 1000) ec56481_1975_1_108

@[reducible] noncomputable def ec56481_1975_1_135 :
    Nat :=
  ec56481_1975_1_82 ec56481_1975_1_48

@[reducible] noncomputable def ec56481_1975_1_139 :
    Nat :=
  ec56481_1975_1_84 ec56481_1975_1_48

@[reducible] noncomputable def ec56481_1975_1_140 :
    Nat :=
  ec56481_1975_1_81 ec56481_1975_1_50

@[reducible] noncomputable def ec56481_1975_1_142 :
    Nat :=
  ec56481_1975_1_78 ec56481_1975_1_54

@[reducible] noncomputable def ec56481_1975_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_134

@[reducible] noncomputable def ec56481_1975_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_134

@[reducible] noncomputable def ec56481_1975_1_146 :
    Nat :=
  ec56481_1975_1_143 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_147 :
    Nat :=
  ec56481_1975_1_145 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_148 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1975_1_135

@[reducible] noncomputable def ec56481_1975_1_154 :
    Nat :=
  Nat.mul (nat_lit 2) ec56481_1975_1_146

@[reducible] noncomputable def ec56481_1975_1_156 :
    Nat :=
  Nat.mul (nat_lit 4) ec56481_1975_1_147

@[reducible] noncomputable def ec56481_1975_1_158 :
    Nat :=
  ec56481_1975_1_145 ec56481_1975_1_0

@[reducible] noncomputable def ec56481_1975_1_159 :
    Nat :=
  ec56481_1975_1_143 ec56481_1975_1_0

@[reducible] noncomputable def ec56481_1975_1_168 :
    Nat :=
  ec56481_1975_1_145 ec56481_1975_1_55

@[reducible] noncomputable def ec56481_1975_1_169 :
    Nat :=
  ec56481_1975_1_143 ec56481_1975_1_55

@[reducible] noncomputable def ec56481_1975_1_170 :
    Nat :=
  Nat.add ec56481_1975_1_87 ec56481_1975_1_102

@[reducible] noncomputable def ec56481_1975_1_175 :
    Nat :=
  ec56481_1975_1_145 ec56481_1975_1_72

@[reducible] noncomputable def ec56481_1975_1_176 :
    Nat :=
  Nat.add ec56481_1975_1_92 ec56481_1975_1_123

@[reducible] noncomputable def ec56481_1975_1_179 :
    Nat :=
  ec56481_1975_1_143 ec56481_1975_1_72

@[reducible] noncomputable def ec56481_1975_1_181 :
    Nat :=
  Nat.add ec56481_1975_1_123 ec56481_1975_1_103

@[reducible] noncomputable def ec56481_1975_1_184 :
    Nat :=
  ec56481_1975_1_145 ec56481_1975_1_101

@[reducible] noncomputable def ec56481_1975_1_185 :
    Nat :=
  Nat.add ec56481_1975_1_113 ec56481_1975_1_111

@[reducible] noncomputable def ec56481_1975_1_187 :
    Nat :=
  Nat.add ec56481_1975_1_106 ec56481_1975_1_109

@[reducible] noncomputable def ec56481_1975_1_188 :
    Nat :=
  ec56481_1975_1_143 ec56481_1975_1_101

@[reducible] noncomputable def ec56481_1975_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_189

@[reducible] noncomputable def ec56481_1975_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_186

@[reducible] noncomputable def ec56481_1975_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_189

@[reducible] noncomputable def ec56481_1975_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_186

@[reducible] noncomputable def ec56481_1975_1_195 :
    Nat :=
  ec56481_1975_1_194 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_196 :
    Nat :=
  Nat.add ec56481_1975_1_118 ec56481_1975_1_139

@[reducible] noncomputable def ec56481_1975_1_197 :
    Nat :=
  ec56481_1975_1_191 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_199 :
    Nat :=
  ec56481_1975_1_193 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_200 :
    Nat :=
  ec56481_1975_1_145 ec56481_1975_1_105

@[reducible] noncomputable def ec56481_1975_1_201 :
    Nat :=
  ec56481_1975_1_192 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_202 :
    Nat :=
  ec56481_1975_1_143 ec56481_1975_1_105

@[reducible] noncomputable def ec56481_1975_1_204 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec56481_1975_1_187

@[reducible] noncomputable def ec56481_1975_1_207 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_27

@[reducible] noncomputable def ec56481_1975_1_208 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_1975_1_195

@[reducible] noncomputable def ec56481_1975_1_209 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1975_1_199

@[reducible] noncomputable def ec56481_1975_1_210 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_27

@[reducible] noncomputable def ec56481_1975_1_211 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_35

@[reducible] noncomputable def ec56481_1975_1_212 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1975_1_201

@[reducible] noncomputable def ec56481_1975_1_213 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1975_1_197

@[reducible] noncomputable def ec56481_1975_1_214 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec56481_1975_1_199

@[reducible] noncomputable def ec56481_1975_1_215 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_35

@[reducible] noncomputable def ec56481_1975_1_217 :
    Nat :=
  Nat.add ec56481_1975_1_133 ec56481_1975_1_140

@[reducible] noncomputable def ec56481_1975_1_218 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1975_1_195

@[reducible] noncomputable def ec56481_1975_1_221 :
    Nat :=
  ec56481_1975_1_7 ec56481_1975_1_196

@[reducible] noncomputable def ec56481_1975_1_223 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_45

@[reducible] noncomputable def ec56481_1975_1_224 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1975_1_215

@[reducible] noncomputable def ec56481_1975_1_225 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_45

@[reducible] noncomputable def ec56481_1975_1_226 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_58

@[reducible] noncomputable def ec56481_1975_1_227 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_58

theorem ec56481_1975_1_229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_220 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_220 g))) (ec56481_1975_1_220 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1975_1_220 g)

theorem ec56481_1975_1_230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_220 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1975_1_229 g).1

theorem ec56481_1975_1_231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_220 g))) (ec56481_1975_1_220 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1975_1_229 g).2

theorem ec56481_1975_1_232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (ec56481_1975_1_222 g) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec56481_1975_1_222 g)))) (And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec56481_1975_1_222 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@LE.le.{0} Real Real.instLE (ec56481_1975_1_222 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec56481_1975_1_222 g))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec56481_1975_1_222 g)

@[reducible] noncomputable def ec56481_1975_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49499999999999929)) ec56481_1975_1_218

@[reducible] noncomputable def ec56481_1975_1_235 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65272855999998951423)) ec56481_1975_1_209

@[reducible] noncomputable def ec56481_1975_1_237 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_74

@[reducible] noncomputable def ec56481_1975_1_240 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_74

@[reducible] noncomputable def ec56481_1975_1_242 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_70

@[reducible] noncomputable def ec56481_1975_1_243 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_70

theorem ec56481_1975_1_244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_238 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_238 g))) (ec56481_1975_1_238 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1975_1_238 g)

@[reducible] noncomputable def ec56481_1975_1_246 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_104

@[reducible] noncomputable def ec56481_1975_1_247 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_104

@[reducible] noncomputable def ec56481_1975_1_248 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_1975_1_242

@[reducible] noncomputable def ec56481_1975_1_249 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_94

@[reducible] noncomputable def ec56481_1975_1_250 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_94

@[reducible] noncomputable def ec56481_1975_1_251 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_1975_1_243

@[reducible] noncomputable def ec56481_1975_1_256 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_114

@[reducible] noncomputable def ec56481_1975_1_257 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_114

@[reducible] noncomputable def ec56481_1975_1_258 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_119

@[reducible] noncomputable def ec56481_1975_1_259 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_119

@[reducible] noncomputable def ec56481_1975_1_260 :
    Nat :=
  Nat.add ec56481_1975_1_142 ec56481_1975_1_181

@[reducible] noncomputable def ec56481_1975_1_261 :
    Nat :=
  Nat.add ec56481_1975_1_156 ec56481_1975_1_159

theorem ec56481_1975_1_263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (ec56481_1975_1_222 g) (@Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) ec56481_1975_1_61)) (And (@LE.le.{0} Real Real.instLE ec56481_1975_1_61 (@Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) ec56481_1975_1_61)) (And (@LE.le.{0} Real Real.instLE (ec56481_1975_1_222 g) ec56481_1975_1_61 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) ec56481_1975_1_61) ec56481_1975_1_61) (@LE.le.{0} Real Real.instLE ec56481_1975_1_61 (ec56481_1975_1_222 g) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) ec56481_1975_1_61) (ec56481_1975_1_222 g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec56481_1975_1_222 g) ec56481_1975_1_61

theorem ec56481_1975_1_266 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1975_1_245 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1975_1_245 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1975_1_245 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1975_1_245 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1975_1_245 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1975_1_245 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1975_1_245 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1975_1_245 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1975_1_245 g) → @LE.le.{0} Real Real.instLE (ec56481_1975_1_245 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_245 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_245 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1975_1_267 :
    Nat :=
  Nat.mul (nat_lit 100000) ec56481_1975_1_258

@[reducible] noncomputable def ec56481_1975_1_268 :
    Nat :=
  Nat.mul (nat_lit 100000) ec56481_1975_1_257

@[reducible] noncomputable def ec56481_1975_1_270 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_138

@[reducible] noncomputable def ec56481_1975_1_271 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_136

@[reducible] noncomputable def ec56481_1975_1_272 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_136

@[reducible] noncomputable def ec56481_1975_1_273 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_138

@[reducible] noncomputable def ec56481_1975_1_274 :
    Nat :=
  Nat.add ec56481_1975_1_158 ec56481_1975_1_169

@[reducible] noncomputable def ec56481_1975_1_275 :
    Nat :=
  Nat.mul (nat_lit 1000) ec56481_1975_1_256

@[reducible] noncomputable def ec56481_1975_1_277 :
    Nat :=
  Nat.mul (nat_lit 400) ec56481_1975_1_259

@[reducible] noncomputable def ec56481_1975_1_280 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_150

@[reducible] noncomputable def ec56481_1975_1_282 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_150

@[reducible] noncomputable def ec56481_1975_1_283 :
    Nat :=
  Nat.add ec56481_1975_1_148 ec56481_1975_1_185

@[reducible] noncomputable def ec56481_1975_1_284 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_149

@[reducible] noncomputable def ec56481_1975_1_285 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_149

@[reducible] noncomputable def ec56481_1975_1_287 :
    Nat :=
  ec56481_1975_1_18 ec56481_1975_1_274

@[reducible] noncomputable def ec56481_1975_1_289 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_157

@[reducible] noncomputable def ec56481_1975_1_290 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_157

@[reducible] noncomputable def ec56481_1975_1_291 :
    Nat :=
  Nat.add ec56481_1975_1_168 ec56481_1975_1_179

@[reducible] noncomputable def ec56481_1975_1_292 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_153

@[reducible] noncomputable def ec56481_1975_1_293 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_153

theorem ec56481_1975_1_298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_294 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_294 g))) (ec56481_1975_1_294 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1975_1_294 g)

@[reducible] noncomputable def ec56481_1975_1_301 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_173

@[reducible] noncomputable def ec56481_1975_1_302 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_167

@[reducible] noncomputable def ec56481_1975_1_305 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_167

@[reducible] noncomputable def ec56481_1975_1_307 :
    Nat :=
  Nat.add ec56481_1975_1_200 ec56481_1975_1_154

@[reducible] noncomputable def ec56481_1975_1_309 :
    Nat :=
  ec56481_1975_1_18 ec56481_1975_1_291

@[reducible] noncomputable def ec56481_1975_1_311 :
    Nat :=
  ec56481_1975_1_191 ec56481_1975_1_178

@[reducible] noncomputable def ec56481_1975_1_312 :
    Nat :=
  ec56481_1975_1_194 ec56481_1975_1_177

@[reducible] noncomputable def ec56481_1975_1_313 :
    Nat :=
  ec56481_1975_1_193 ec56481_1975_1_178

@[reducible] noncomputable def ec56481_1975_1_314 :
    Nat :=
  ec56481_1975_1_192 ec56481_1975_1_177

theorem ec56481_1975_1_320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_316 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_316 g))) (ec56481_1975_1_316 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1975_1_316 g)

@[reducible] noncomputable def ec56481_1975_1_321 :
    Nat :=
  ec56481_1975_1_18 ec56481_1975_1_307

theorem ec56481_1975_1_322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1975_1_316 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1975_1_320 g).1

theorem ec56481_1975_1_323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1975_1_316 g))) (ec56481_1975_1_316 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1975_1_320 g).2

@[reducible] noncomputable def ec56481_1975_1_326 :
    Nat :=
  Nat.add ec56481_1975_1_188 ec56481_1975_1_202

theorem ec56481_1975_1_340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1975_1_222 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1975_1_222 g) (ec56481_1975_1_230 g)

theorem ec56481_1975_1_341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621439999995805700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621439999995805700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)

@[reducible] noncomputable def ec56481_1975_1_342 :
    Nat :=
  Nat.add ec56481_1975_1_207 ec56481_1975_1_251

@[reducible] noncomputable def ec56481_1975_1_343 :
    Nat :=
  Nat.add ec56481_1975_1_213 ec56481_1975_1_250

theorem ec56481_1975_1_344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec56481_1975_1_220 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1975_1_220 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1975_1_164 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))

theorem ec56481_1975_1_346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621439999995805700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621439999995805700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)

@[reducible] noncomputable def ec56481_1975_1_347 :
    Nat :=
  Nat.add ec56481_1975_1_212 ec56481_1975_1_247

@[reducible] noncomputable def ec56481_1975_1_348 :
    Nat :=
  Nat.add ec56481_1975_1_248 ec56481_1975_1_208

theorem ec56481_1975_1_349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) ec56481_1975_1_46 (ec56481_1975_1_329 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)

@[reducible] noncomputable def ec56481_1975_1_350 :
    Nat :=
  Nat.add ec56481_1975_1_225 ec56481_1975_1_237

theorem ec56481_1975_1_351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)

theorem ec56481_1975_1_352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) ec56481_1975_1_69 (ec56481_1975_1_327 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)

theorem ec56481_1975_1_353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_69 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)

theorem ec56481_1975_1_355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_69 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)

theorem ec56481_1975_1_356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_345 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_345 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_345 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_345 g)

theorem ec56481_1975_1_357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_354 g)

@[reducible] noncomputable def ec56481_1975_1_358 :
    Nat :=
  ec56481_1975_1_4 ec56481_1975_1_347

@[reducible] noncomputable def ec56481_1975_1_360 :
    Nat :=
  ec56481_1975_1_2 ec56481_1975_1_343

@[reducible] noncomputable def ec56481_1975_1_361 :
    Nat :=
  Nat.add ec56481_1975_1_210 ec56481_1975_1_271

@[reducible] noncomputable def ec56481_1975_1_362 :
    Nat :=
  Nat.add ec56481_1975_1_273 ec56481_1975_1_223

@[reducible] noncomputable def ec56481_1975_1_364 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_361

@[reducible] noncomputable def ec56481_1975_1_365 :
    Nat :=
  Nat.add ec56481_1975_1_249 ec56481_1975_1_259

@[reducible] noncomputable def ec56481_1975_1_366 :
    Nat :=
  Nat.add ec56481_1975_1_246 ec56481_1975_1_256

@[reducible] noncomputable def ec56481_1975_1_367 :
    Nat :=
  ec56481_1975_1_7 ec56481_1975_1_362

@[reducible] noncomputable def ec56481_1975_1_368 :
    Nat :=
  Nat.add ec56481_1975_1_284 ec56481_1975_1_240

@[reducible] noncomputable def ec56481_1975_1_369 :
    Nat :=
  Nat.add ec56481_1975_1_290 ec56481_1975_1_226

@[reducible] noncomputable def ec56481_1975_1_370 :
    Nat :=
  Nat.add ec56481_1975_1_175 ec56481_1975_1_326

@[reducible] noncomputable def ec56481_1975_1_371 :
    Nat :=
  ec56481_1975_1_4 ec56481_1975_1_366

@[reducible] noncomputable def ec56481_1975_1_372 :
    Nat :=
  ec56481_1975_1_2 ec56481_1975_1_365

@[reducible] noncomputable def ec56481_1975_1_373 :
    Nat :=
  Nat.add ec56481_1975_1_313 ec56481_1975_1_214

@[reducible] noncomputable def ec56481_1975_1_374 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_369

@[reducible] noncomputable def ec56481_1975_1_375 :
    Nat :=
  ec56481_1975_1_18 ec56481_1975_1_370

@[reducible] noncomputable def ec56481_1975_1_376 :
    Nat :=
  ec56481_1975_1_14 ec56481_1975_1_368

@[reducible] noncomputable def ec56481_1975_1_378 :
    Nat :=
  Nat.add ec56481_1975_1_277 ec56481_1975_1_270

@[reducible] noncomputable def ec56481_1975_1_379 :
    Nat :=
  Nat.add ec56481_1975_1_261 ec56481_1975_1_287

@[reducible] noncomputable def ec56481_1975_1_380 :
    Nat :=
  Nat.add ec56481_1975_1_282 ec56481_1975_1_275

@[reducible] noncomputable def ec56481_1975_1_381 :
    Nat :=
  Nat.add ec56481_1975_1_272 ec56481_1975_1_280

@[reducible] noncomputable def ec56481_1975_1_382 :
    Nat :=
  ec56481_1975_1_7 ec56481_1975_1_378

@[reducible] noncomputable def ec56481_1975_1_383 :
    Nat :=
  Nat.add ec56481_1975_1_312 ec56481_1975_1_251

@[reducible] noncomputable def ec56481_1975_1_384 :
    Nat :=
  Nat.add ec56481_1975_1_267 ec56481_1975_1_292

@[reducible] noncomputable def ec56481_1975_1_385 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_380

@[reducible] noncomputable def ec56481_1975_1_387 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_381

@[reducible] noncomputable def ec56481_1975_1_390 :
    Nat :=
  Nat.add ec56481_1975_1_268 ec56481_1975_1_305

@[reducible] noncomputable def ec56481_1975_1_391 :
    Nat :=
  Nat.add ec56481_1975_1_293 ec56481_1975_1_285

@[reducible] noncomputable def ec56481_1975_1_392 :
    Nat :=
  ec56481_1975_1_14 ec56481_1975_1_384

theorem ec56481_1975_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec56481_1975_1_388 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_17 (ec56481_1975_1_388 g)

theorem ec56481_1975_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_389 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec56481_1975_1_389 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_20 (ec56481_1975_1_389 g)

@[reducible] noncomputable def ec56481_1975_1_396 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_390

@[reducible] noncomputable def ec56481_1975_1_397 :
    Nat :=
  ec56481_1975_1_14 ec56481_1975_1_391

@[reducible] noncomputable def ec56481_1975_1_398 :
    Nat :=
  Nat.add ec56481_1975_1_302 ec56481_1975_1_289

@[reducible] noncomputable def ec56481_1975_1_399 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_398

@[reducible] noncomputable def ec56481_1975_1_400 :
    Nat :=
  Nat.add ec56481_1975_1_311 ec56481_1975_1_301

@[reducible] noncomputable def ec56481_1975_1_401 :
    Nat :=
  Nat.add ec56481_1975_1_350 ec56481_1975_1_211

@[reducible] noncomputable def ec56481_1975_1_402 :
    Nat :=
  Nat.add ec56481_1975_1_233 ec56481_1975_1_348

theorem ec56481_1975_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) ec56481_1975_1_67 (ec56481_1975_1_394 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)

theorem ec56481_1975_1_405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_67 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)

theorem ec56481_1975_1_406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)

theorem ec56481_1975_1_408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_67 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)

@[reducible] noncomputable def ec56481_1975_1_409 :
    Nat :=
  ec56481_1975_1_7 ec56481_1975_1_401

theorem ec56481_1975_1_410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_404 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_404 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_404 g)

@[reducible] noncomputable def ec56481_1975_1_419 :
    Nat :=
  Nat.add ec56481_1975_1_224 ec56481_1975_1_373

@[reducible] noncomputable def ec56481_1975_1_420 :
    Nat :=
  Nat.add ec56481_1975_1_372 ec56481_1975_1_235

@[reducible] noncomputable def ec56481_1975_1_422 :
    Nat :=
  Nat.add ec56481_1975_1_314 ec56481_1975_1_342

theorem ec56481_1975_1_423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_404 g) ec56481_1975_1_60 ec56481_1975_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_404 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec56481_1975_1_60) (Nat.mul n ec56481_1975_1_88) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1975_1_404 g) ec56481_1975_1_60 ec56481_1975_1_88

@[reducible] noncomputable def ec56481_1975_1_424 :
    Nat :=
  Nat.add ec56481_1975_1_227 ec56481_1975_1_383

@[reducible] noncomputable def ec56481_1975_1_425 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_422

theorem ec56481_1975_1_426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_75 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)

theorem ec56481_1975_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)

theorem ec56481_1975_1_428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_75 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)

theorem ec56481_1975_1_430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) ec56481_1975_1_75 (ec56481_1975_1_418 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)

@[reducible] noncomputable def ec56481_1975_1_431 :
    Nat :=
  ec56481_1975_1_31 ec56481_1975_1_424

@[reducible] noncomputable def ec56481_1975_1_433 :
    Nat :=
  Nat.add ec56481_1975_1_309 ec56481_1975_1_375

theorem ec56481_1975_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec56481_1975_1_316 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1975_1_316 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1975_1_264 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 1) (ec56481_1975_1_174 ec56481_1975_1_49 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))

@[reducible] noncomputable def ec56481_1975_1_437 :
    Nat :=
  Nat.add ec56481_1975_1_321 ec56481_1975_1_379

theorem ec56481_1975_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_438 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec56481_1975_1_438 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_20 (ec56481_1975_1_438 g)

theorem ec56481_1975_1_440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_436 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec56481_1975_1_436 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_20 (ec56481_1975_1_436 g)

theorem ec56481_1975_1_441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_435 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec56481_1975_1_435 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_20 (ec56481_1975_1_435 g)

@[reducible] noncomputable def ec56481_1975_1_444 :
    Nat :=
  Nat.add ec56481_1975_1_367 ec56481_1975_1_382

@[reducible] noncomputable def ec56481_1975_1_445 :
    Nat :=
  Nat.add ec56481_1975_1_358 ec56481_1975_1_399

@[reducible] noncomputable def ec56481_1975_1_448 :
    Nat :=
  Nat.add ec56481_1975_1_364 ec56481_1975_1_402

@[reducible] noncomputable def ec56481_1975_1_449 :
    Nat :=
  Nat.add ec56481_1975_1_387 ec56481_1975_1_385

theorem ec56481_1975_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) ec56481_1975_1_8 ec56481_1975_1_117 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) ec56481_1975_1_8 (ec56481_1975_1_279 g) ec56481_1975_1_117 (ec56481_1975_1_349 g)

@[reducible] noncomputable def ec56481_1975_1_452 :
    Nat :=
  Nat.add ec56481_1975_1_397 ec56481_1975_1_400

theorem ec56481_1975_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) ec56481_1975_1_50 (ec56481_1975_1_163 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_351 g ec56481_1975_1_50 (ec56481_1975_1_220 g) (ec56481_1975_1_163 g) (ec56481_1975_1_352 g)

@[reducible] noncomputable def ec56481_1975_1_455 :
    Nat :=
  Nat.add ec56481_1975_1_409 ec56481_1975_1_419

@[reducible] noncomputable def ec56481_1975_1_459 :
    Nat :=
  Nat.add ec56481_1975_1_425 ec56481_1975_1_431

@[reducible] noncomputable def ec56481_1975_1_460 :
    Nat :=
  Nat.add ec56481_1975_1_371 ec56481_1975_1_445

@[reducible] noncomputable def ec56481_1975_1_461 :
    Nat :=
  Nat.add ec56481_1975_1_392 ec56481_1975_1_444

@[reducible] noncomputable def ec56481_1975_1_462 :
    Nat :=
  Nat.add ec56481_1975_1_360 ec56481_1975_1_452

theorem ec56481_1975_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)) ec56481_1975_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_46 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_341 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621439999995805700)) (ec56481_1975_1_451 g)

@[reducible] noncomputable def ec56481_1975_1_464 :
    Nat :=
  Nat.add ec56481_1975_1_396 ec56481_1975_1_449

theorem ec56481_1975_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) ec56481_1975_1_3 ec56481_1975_1_122 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_351 g ec56481_1975_1_3 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_122 (ec56481_1975_1_454 g)

theorem ec56481_1975_1_468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) ec56481_1975_1_48 (ec56481_1975_1_315 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_406 g ec56481_1975_1_48 (ec56481_1975_1_236 g) (ec56481_1975_1_315 g) (ec56481_1975_1_403 g)

@[reducible] noncomputable def ec56481_1975_1_469 :
    Nat :=
  Nat.add ec56481_1975_1_376 ec56481_1975_1_455

@[reducible] noncomputable def ec56481_1975_1_471 :
    Nat :=
  Nat.add ec56481_1975_1_374 ec56481_1975_1_459

theorem ec56481_1975_1_473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) ec56481_1975_1_54 (ec56481_1975_1_328 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_427 g ec56481_1975_1_54 (ec56481_1975_1_295 g) (ec56481_1975_1_328 g) (ec56481_1975_1_430 g)

theorem ec56481_1975_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)

theorem ec56481_1975_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_134 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)

theorem ec56481_1975_1_478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_134 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)

theorem ec56481_1975_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_134 (ec56481_1975_1_474 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)

theorem ec56481_1975_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_477 g)

theorem ec56481_1975_1_481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_477 g)

theorem ec56481_1975_1_482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_477 g)

theorem ec56481_1975_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_477 g)

theorem ec56481_1975_1_484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_477 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1975_1_477 g)

@[reducible] noncomputable def ec56481_1975_1_485 :
    Nat :=
  Nat.add ec56481_1975_1_420 ec56481_1975_1_462

@[reducible] noncomputable def ec56481_1975_1_488 :
    Nat :=
  Nat.add ec56481_1975_1_448 ec56481_1975_1_460

theorem ec56481_1975_1_489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) ec56481_1975_1_29 ec56481_1975_1_115 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_406 g ec56481_1975_1_29 (ec56481_1975_1_222 g) ec56481_1975_1_115 (ec56481_1975_1_468 g)

theorem ec56481_1975_1_492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_186 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)

theorem ec56481_1975_1_493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_186 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)

theorem ec56481_1975_1_494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_186 (ec56481_1975_1_491 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)

theorem ec56481_1975_1_495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)

theorem ec56481_1975_1_497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1975_1_496 g)

theorem ec56481_1975_1_498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1975_1_496 g)

theorem ec56481_1975_1_499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1975_1_496 g)

theorem ec56481_1975_1_500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1975_1_496 g)

theorem ec56481_1975_1_501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_496 g)

theorem ec56481_1975_1_502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1975_1_496 g)

theorem ec56481_1975_1_503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_496 g)

theorem ec56481_1975_1_504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_496 g)

theorem ec56481_1975_1_505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_496 g)

theorem ec56481_1975_1_507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) ec56481_1975_1_16 ec56481_1975_1_120 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_427 g ec56481_1975_1_16 (ec56481_1975_1_279 g) ec56481_1975_1_120 (ec56481_1975_1_473 g)

theorem ec56481_1975_1_508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)) (ec56481_1975_1_279 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_75 ec56481_1975_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_428 g ec56481_1975_1_16 (ec56481_1975_1_279 g) ec56481_1975_1_120 (ec56481_1975_1_473 g)

theorem ec56481_1975_1_509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)) ec56481_1975_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_67 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_408 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000000262148)) (ec56481_1975_1_489 g)

theorem ec56481_1975_1_510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_189 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)

theorem ec56481_1975_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)

@[reducible] noncomputable def ec56481_1975_1_513 :
    Nat :=
  Nat.add ec56481_1975_1_461 ec56481_1975_1_469

theorem ec56481_1975_1_514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_189 (ec56481_1975_1_506 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)

theorem ec56481_1975_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1975_1_189 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)

theorem ec56481_1975_1_516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_511 g)

theorem ec56481_1975_1_517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_511 g)

theorem ec56481_1975_1_518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_511 g)

theorem ec56481_1975_1_519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_511 g)

theorem ec56481_1975_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1975_1_511 g)

theorem ec56481_1975_1_521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1975_1_511 g)

theorem ec56481_1975_1_522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1975_1_511 g)

@[reducible] noncomputable def ec56481_1975_1_523 :
    Nat :=
  Nat.add ec56481_1975_1_464 ec56481_1975_1_471

theorem ec56481_1975_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_331 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec56481_1975_1_32 (ec56481_1975_1_331 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125 ec56481_1975_1_144 (@Eq.mpr.{0} (ec56481_1975_1_337 g (ec56481_1975_1_331 g)) (ec56481_1975_1_337 g (ec56481_1975_1_331 g)) (@id.{0} (@Eq.{1} Prop (ec56481_1975_1_337 g (ec56481_1975_1_331 g)) (ec56481_1975_1_337 g (ec56481_1975_1_331 g))) (ec56481_1975_1_216 (fun (_a : Real) ↦ ec56481_1975_1_337 g (ec56481_1975_1_308 g _a)) ec56481_1975_1_288)) (@Eq.refl.{1} Real (ec56481_1975_1_331 g)))

theorem ec56481_1975_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec56481_1975_1_334 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec56481_1975_1_32 (ec56481_1975_1_334 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_1975_1_125 ec56481_1975_1_144 (@Eq.mpr.{0} (ec56481_1975_1_338 g (ec56481_1975_1_334 g)) (ec56481_1975_1_338 g (ec56481_1975_1_334 g)) (@id.{0} (@Eq.{1} Prop (ec56481_1975_1_338 g (ec56481_1975_1_334 g)) (ec56481_1975_1_338 g (ec56481_1975_1_334 g))) (ec56481_1975_1_216 (fun (_a : Real) ↦ ec56481_1975_1_338 g (ec56481_1975_1_303 g _a)) ec56481_1975_1_288)) (@Eq.refl.{1} Real (ec56481_1975_1_334 g)))

theorem ec56481_1975_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_105 (ec56481_1975_1_467 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_475 g ec56481_1975_1_105 (ec56481_1975_1_335 g) (ec56481_1975_1_467 g) (ec56481_1975_1_479 g)

theorem ec56481_1975_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_177 (ec56481_1975_1_487 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_177 (ec56481_1975_1_304 g) (ec56481_1975_1_487 g) (ec56481_1975_1_494 g)

theorem ec56481_1975_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_178 (ec56481_1975_1_490 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_178 (ec56481_1975_1_294 g) (ec56481_1975_1_490 g) (ec56481_1975_1_514 g)

theorem ec56481_1975_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_101 (ec56481_1975_1_457 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_475 g ec56481_1975_1_101 (ec56481_1975_1_295 g) (ec56481_1975_1_457 g) (ec56481_1975_1_526 g)

theorem ec56481_1975_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_72 (ec56481_1975_1_407 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_475 g ec56481_1975_1_72 (ec56481_1975_1_421 g) (ec56481_1975_1_407 g) (ec56481_1975_1_529 g)

theorem ec56481_1975_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_167 (ec56481_1975_1_472 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_167 (ec56481_1975_1_316 g) (ec56481_1975_1_472 g) (ec56481_1975_1_527 g)

theorem ec56481_1975_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_173 (ec56481_1975_1_486 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_173 (ec56481_1975_1_310 g) (ec56481_1975_1_486 g) (ec56481_1975_1_528 g)

theorem ec56481_1975_1_533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_55 (ec56481_1975_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_475 g ec56481_1975_1_55 (ec56481_1975_1_297 g) (ec56481_1975_1_306 g) (ec56481_1975_1_530 g)

theorem ec56481_1975_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) ec56481_1975_1_0 (ec56481_1975_1_262 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_475 g ec56481_1975_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_262 g) (ec56481_1975_1_533 g)

theorem ec56481_1975_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_134 ec56481_1975_1_0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_478 g ec56481_1975_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_262 g) (ec56481_1975_1_533 g)

theorem ec56481_1975_1_536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_157 (ec56481_1975_1_465 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_157 (ec56481_1975_1_325 g) (ec56481_1975_1_465 g) (ec56481_1975_1_531 g)

theorem ec56481_1975_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_153 (ec56481_1975_1_470 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_153 (ec56481_1975_1_316 g) (ec56481_1975_1_470 g) (ec56481_1975_1_532 g)

theorem ec56481_1975_1_538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_150 (ec56481_1975_1_456 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_150 (ec56481_1975_1_220 g) (ec56481_1975_1_456 g) (ec56481_1975_1_536 g)

theorem ec56481_1975_1_539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_149 (ec56481_1975_1_458 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_149 (ec56481_1975_1_325 g) (ec56481_1975_1_458 g) (ec56481_1975_1_537 g)

theorem ec56481_1975_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_136 (ec56481_1975_1_446 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_136 (ec56481_1975_1_236 g) (ec56481_1975_1_446 g) (ec56481_1975_1_538 g)

theorem ec56481_1975_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_138 (ec56481_1975_1_453 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_138 (ec56481_1975_1_238 g) (ec56481_1975_1_453 g) (ec56481_1975_1_539 g)

theorem ec56481_1975_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_186 ec56481_1975_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_492 g ec56481_1975_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_443 g) (ec56481_1975_1_540 g)

theorem ec56481_1975_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_114 (ec56481_1975_1_443 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_443 g) (ec56481_1975_1_540 g)

theorem ec56481_1975_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_119 (ec56481_1975_1_447 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_447 g) (ec56481_1975_1_541 g)

theorem ec56481_1975_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_189 ec56481_1975_1_119) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_510 g ec56481_1975_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_447 g) (ec56481_1975_1_541 g)

theorem ec56481_1975_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_104 (ec56481_1975_1_411 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_104 ec56481_1975_1_265 (ec56481_1975_1_411 g) (ec56481_1975_1_543 g)

theorem ec56481_1975_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_94 (ec56481_1975_1_432 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_94 ec56481_1975_1_265 (ec56481_1975_1_432 g) (ec56481_1975_1_544 g)

theorem ec56481_1975_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_70 (ec56481_1975_1_363 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_70 ec56481_1975_1_180 (ec56481_1975_1_363 g) (ec56481_1975_1_546 g)

theorem ec56481_1975_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_74 (ec56481_1975_1_417 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_74 (ec56481_1975_1_38 g) (ec56481_1975_1_417 g) (ec56481_1975_1_547 g)

theorem ec56481_1975_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (ec56481_1975_1_38 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_189 ec56481_1975_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_510 g ec56481_1975_1_74 (ec56481_1975_1_38 g) (ec56481_1975_1_417 g) (ec56481_1975_1_547 g)

theorem ec56481_1975_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1975_1_180) (Nat.mul (nat_lit 1) ec56481_1975_1_243) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_498 g ec56481_1975_1_180 ec56481_1975_1_243 (nat_lit 1) (ec56481_1975_1_492 g ec56481_1975_1_70 ec56481_1975_1_180 (ec56481_1975_1_363 g) (ec56481_1975_1_546 g))

theorem ec56481_1975_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_58 (ec56481_1975_1_336 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_58 (ec56481_1975_1_38 g) (ec56481_1975_1_336 g) (ec56481_1975_1_548 g)

theorem ec56481_1975_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_45 (ec56481_1975_1_339 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_45 (ec56481_1975_1_254 g) (ec56481_1975_1_339 g) (ec56481_1975_1_549 g)

theorem ec56481_1975_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) ec56481_1975_1_27 ec56481_1975_1_124 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_495 g ec56481_1975_1_27 (ec56481_1975_1_286 g) ec56481_1975_1_124 (ec56481_1975_1_552 g)

theorem ec56481_1975_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)) ec56481_1975_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_186 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_492 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198000000039801800)) (ec56481_1975_1_554 g)

theorem ec56481_1975_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) ec56481_1975_1_35 ec56481_1975_1_121 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_512 g ec56481_1975_1_35 (ec56481_1975_1_299 g) ec56481_1975_1_121 (ec56481_1975_1_553 g)

theorem ec56481_1975_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) ec56481_1975_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1975_1_189 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_510 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261091424052324715264)) (ec56481_1975_1_556 g)

theorem ec56481_1975_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_387 ec56481_1975_1_385) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_387 ec56481_1975_1_385 Bool.false Bool.false (ec56481_1975_1_501 g ec56481_1975_1_381 Bool.false (nat_lit 49) (ec56481_1975_1_500 g (ec56481_1975_1_236 g) (ec56481_1975_1_220 g) ec56481_1975_1_272 ec56481_1975_1_280 (ec56481_1975_1_493 g ec56481_1975_1_136 (ec56481_1975_1_236 g) (ec56481_1975_1_446 g) (ec56481_1975_1_538 g)) (ec56481_1975_1_492 g ec56481_1975_1_150 (ec56481_1975_1_220 g) (ec56481_1975_1_456 g) (ec56481_1975_1_536 g)) (ec56481_1975_1_231 g)))

theorem ec56481_1975_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_429 g) (Nat.add ec56481_1975_1_92 ec56481_1975_1_123) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1975_1_429 g) ec56481_1975_1_60 (ec56481_1975_1_279 g) ec56481_1975_1_92 ec56481_1975_1_123 (ec56481_1975_1_426 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec56481_1975_1_507 g)) (ec56481_1975_1_508 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g) (Nat.add ec56481_1975_1_170 ec56481_1975_1_132) ec56481_1975_1_60 (ec56481_1975_1_279 g) ec56481_1975_1_66 (ec56481_1975_1_59 ec56481_1975_1_8) (ec56481_1975_1_463 g) (ec56481_1975_1_346 g ec56481_1975_1_8 (ec56481_1975_1_279 g) ec56481_1975_1_117 (ec56481_1975_1_349 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_345 g) ec56481_1975_1_170 ec56481_1975_1_132 Bool.true Bool.true (ec56481_1975_1_356 g ec56481_1975_1_80 (ec56481_1975_1_279 g) ec56481_1975_1_87 ec56481_1975_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_345 g) ec56481_1975_1_60 ec56481_1975_1_68 (nat_lit 655359999998951424) (ec56481_1975_1_346 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621439999995805700)) (ec56481_1975_1_451 g))) (ec56481_1975_1_341 g ec56481_1975_1_8 (ec56481_1975_1_279 g) ec56481_1975_1_117 (ec56481_1975_1_349 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec56481_1975_1_80 (ec56481_1975_1_222 g) (ec56481_1975_1_279 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g) (Nat.add ec56481_1975_1_221 ec56481_1975_1_283) ec56481_1975_1_80 (ec56481_1975_1_222 g) (Nat.mul (nat_lit 655359999998951424) ec56481_1975_1_88) (ec56481_1975_1_82 ec56481_1975_1_29) (ec56481_1975_1_423 g (nat_lit 655359999998951424) (ec56481_1975_1_509 g)) (ec56481_1975_1_405 g ec56481_1975_1_29 (ec56481_1975_1_222 g) ec56481_1975_1_115 (ec56481_1975_1_468 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_404 g) ec56481_1975_1_221 ec56481_1975_1_283 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_404 g) ec56481_1975_1_196 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1975_1_404 g) ec56481_1975_1_77 (ec56481_1975_1_236 g) ec56481_1975_1_118 ec56481_1975_1_139 (ec56481_1975_1_410 g ec56481_1975_1_60 ec56481_1975_1_99 (nat_lit 10000000000000) (ec56481_1975_1_405 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000000262148)) (ec56481_1975_1_489 g))) (ec56481_1975_1_408 g ec56481_1975_1_48 (ec56481_1975_1_236 g) (ec56481_1975_1_315 g) (ec56481_1975_1_403 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec56481_1975_1_77 (ec56481_1975_1_220 g) (ec56481_1975_1_236 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g) (Nat.add ec56481_1975_1_204 ec56481_1975_1_217) ec56481_1975_1_77 (ec56481_1975_1_220 g) (Nat.mul (nat_lit 10000000000000) ec56481_1975_1_89) (ec56481_1975_1_76 ec56481_1975_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1975_1_354 g) ec56481_1975_1_60 ec56481_1975_1_89 (nat_lit 10000000000000) (ec56481_1975_1_355 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004004)) (ec56481_1975_1_466 g))) (ec56481_1975_1_353 g ec56481_1975_1_50 (ec56481_1975_1_220 g) (ec56481_1975_1_163 g) (ec56481_1975_1_352 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_354 g) ec56481_1975_1_204 ec56481_1975_1_217 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_354 g) ec56481_1975_1_187 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1975_1_354 g) ec56481_1975_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_106 ec56481_1975_1_109 (ec56481_1975_1_357 g ec56481_1975_1_60 ec56481_1975_1_93 (nat_lit 10000000000) (ec56481_1975_1_353 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004004)) (ec56481_1975_1_466 g))) (ec56481_1975_1_355 g ec56481_1975_1_3 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_122 (ec56481_1975_1_454 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec56481_1975_1_86 ec56481_1975_1_265 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec56481_1975_1_265 ec56481_1975_1_86 ec56481_1975_1_377) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1975_1_354 g) (ec56481_1975_1_42 g) (ec56481_1975_1_220 g) ec56481_1975_1_133 ec56481_1975_1_140 (ec56481_1975_1_357 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_108 (nat_lit 1000) (ec56481_1975_1_353 g ec56481_1975_1_3 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_122 (ec56481_1975_1_454 g))) (ec56481_1975_1_355 g ec56481_1975_1_50 (ec56481_1975_1_220 g) (ec56481_1975_1_163 g) (ec56481_1975_1_352 g)) (ec56481_1975_1_344 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec56481_1975_1_236 g) (ec56481_1975_1_220 g) (ec56481_1975_1_231 g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_404 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec56481_1975_1_236 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_222 g) ec56481_1975_1_83) ec56481_1975_1_148 ec56481_1975_1_185 (ec56481_1975_1_410 g (ec56481_1975_1_236 g) ec56481_1975_1_135 (nat_lit 65536) (ec56481_1975_1_405 g ec56481_1975_1_48 (ec56481_1975_1_236 g) (ec56481_1975_1_315 g) (ec56481_1975_1_403 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1975_1_404 g) (ec56481_1975_1_222 g) ec56481_1975_1_83 ec56481_1975_1_113 ec56481_1975_1_111 (ec56481_1975_1_408 g ec56481_1975_1_29 (ec56481_1975_1_222 g) ec56481_1975_1_115 (ec56481_1975_1_468 g)) (ec56481_1975_1_423 g (nat_lit 1048576) (ec56481_1975_1_509 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec56481_1975_1_222 g)).2.1 (ec56481_1975_1_340 g))))) (ec56481_1975_1_263 g).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1975_1_345 g) ec56481_1975_1_98 Bool.true (nat_lit 655359999998951422) (ec56481_1975_1_356 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1975_1_60 (nat_lit 0) ec56481_1975_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1975_1_345 g)) (ec56481_1975_1_463 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

theorem ec56481_1975_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_1975_1_325 g) (ec56481_1975_1_38 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_290 ec56481_1975_1_226) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_497 g (ec56481_1975_1_325 g) (ec56481_1975_1_38 g) ec56481_1975_1_290 ec56481_1975_1_226 (ec56481_1975_1_493 g ec56481_1975_1_157 (ec56481_1975_1_325 g) (ec56481_1975_1_465 g) (ec56481_1975_1_531 g)) (ec56481_1975_1_492 g ec56481_1975_1_58 (ec56481_1975_1_38 g) (ec56481_1975_1_336 g) (ec56481_1975_1_548 g))

theorem ec56481_1975_1_562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_110 g) (ec56481_1975_1_91 (ec56481_1975_1_205 g) ec56481_1975_1_172) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec56481_1975_1_110 g) (ec56481_1975_1_91 (ec56481_1975_1_205 g) ec56481_1975_1_172) (ec56481_1975_1_435 g) (@ec56481_1975_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec56481_1975_1_386 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1975_1_388 g) (ec56481_1975_1_435 g) (ec56481_1975_1_524 g) (ec56481_1975_1_525 g) (@ec56481_1975_1_26 (ec56481_1975_1_331 g) ec56481_1975_1_127 (ec56481_1975_1_388 g) (ec56481_1975_1_435 g) ec56481_1975_1_127 (ec56481_1975_1_435 g) (@ec56481_1975_1_1 (ec56481_1975_1_331 g) (ec56481_1975_1_334 g) ec56481_1975_1_127 (ec56481_1975_1_414 g) ec56481_1975_1_127 (ec56481_1975_1_435 g) (@ec56481_1975_1_25 ec56481_1975_1_130 (ec56481_1975_1_334 g) (ec56481_1975_1_334 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125 (@ec56481_1975_1_5 ec56481_1975_1_130 ec56481_1975_1_130 ec56481_1975_1_130 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_1975_1_125 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec56481_1975_1_137 ec56481_1975_1_130 ec56481_1975_1_130) (nat_lit 1) ec56481_1975_1_95 (@ec56481_1975_1_162 ec56481_1975_1_130 ec56481_1975_1_130 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec56481_1975_1_160 ec56481_1975_1_126 ec56481_1975_1_126 (@Eq.refl.{1} Nat (nat_lit 1)))))) (ec56481_1975_1_10 (ec56481_1975_1_331 g)) (ec56481_1975_1_441 g)) (ec56481_1975_1_393 g) (ec56481_1975_1_441 g))) (@Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec56481_1975_1_21 (ec56481_1975_1_205 g) (ec56481_1975_1_436 g) ec56481_1975_1_172 ec56481_1975_1_276 (ec56481_1975_1_438 g) (@ec56481_1975_1_11 (ec56481_1975_1_155 g) (ec56481_1975_1_389 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1975_1_388 g) (ec56481_1975_1_436 g) (@ec56481_1975_1_11 ec56481_1975_1_79 ec56481_1975_1_276 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec56481_1975_1_386 g) (ec56481_1975_1_389 g) (@ec56481_1975_1_24 ec56481_1975_1_79 (nat_lit 4) (@ec56481_1975_1_64 ec56481_1975_1_79 (nat_lit 4) ec56481_1975_1_161)) (ec56481_1975_1_524 g) (@ec56481_1975_1_26 ec56481_1975_1_128 ec56481_1975_1_127 (ec56481_1975_1_386 g) (ec56481_1975_1_389 g) ec56481_1975_1_127 (ec56481_1975_1_389 g) (@ec56481_1975_1_1 ec56481_1975_1_128 (ec56481_1975_1_331 g) ec56481_1975_1_127 (ec56481_1975_1_333 g) ec56481_1975_1_127 (ec56481_1975_1_389 g) (ec56481_1975_1_281 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125 ec56481_1975_1_442) (ec56481_1975_1_10 ec56481_1975_1_128) (ec56481_1975_1_395 g)) (ec56481_1975_1_17 (ec56481_1975_1_386 g)) (ec56481_1975_1_395 g))) (ec56481_1975_1_525 g) (@ec56481_1975_1_26 (ec56481_1975_1_333 g) ec56481_1975_1_127 (ec56481_1975_1_388 g) (ec56481_1975_1_436 g) ec56481_1975_1_127 (ec56481_1975_1_436 g) (@ec56481_1975_1_1 (ec56481_1975_1_333 g) (ec56481_1975_1_334 g) ec56481_1975_1_127 (ec56481_1975_1_413 g) ec56481_1975_1_127 (ec56481_1975_1_436 g) (@ec56481_1975_1_151 (ec56481_1975_1_334 g) (ec56481_1975_1_330 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125 (ec56481_1975_1_281 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_1975_1_125 ec56481_1975_1_442)) (ec56481_1975_1_10 (ec56481_1975_1_333 g)) (ec56481_1975_1_440 g)) (ec56481_1975_1_393 g) (ec56481_1975_1_440 g))) (@ec56481_1975_1_24 ec56481_1975_1_172 (nat_lit 4) (@ec56481_1975_1_64 ec56481_1975_1_172 (nat_lit 4) ec56481_1975_1_161)) (@Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec56481_1975_1_21 (ec56481_1975_1_436 g) ec56481_1975_1_276 ec56481_1975_1_255 (ec56481_1975_1_438 g) (@Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec56481_1975_1_21 ec56481_1975_1_128 ec56481_1975_1_100 (@Mathlib.Meta.NormNum.IsNNRat.to_raw_eq.{0} Real (nat_lit 1) (nat_lit 4) ec56481_1975_1_53 ec56481_1975_1_228 ec56481_1975_1_359)) (@ec56481_1975_1_26 (ec56481_1975_1_413 g) ec56481_1975_1_127 ec56481_1975_1_255 (ec56481_1975_1_438 g) ec56481_1975_1_127 (ec56481_1975_1_438 g) (@ec56481_1975_1_1 (ec56481_1975_1_413 g) ec56481_1975_1_100 ec56481_1975_1_127 (ec56481_1975_1_412 g) ec56481_1975_1_127 (ec56481_1975_1_438 g) (@ec56481_1975_1_25 (ec56481_1975_1_330 g) ec56481_1975_1_100 (ec56481_1975_1_332 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125 (@ec56481_1975_1_151 ec56481_1975_1_100 ec56481_1975_1_131 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_1975_1_125 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec56481_1975_1_253 (nat_lit 1) ec56481_1975_1_96 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec56481_1975_1_73 ec56481_1975_1_253 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec56481_1975_1_73 ec56481_1975_1_137 ec56481_1975_1_128 ec56481_1975_1_100 (nat_lit 4) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 4) (nat_lit 1) (nat_lit 4) ec56481_1975_1_160 ec56481_1975_1_252 (@Mathlib.Meta.NormNum.IsNNRat.of_raw.{0} Real ec56481_1975_1_53 (nat_lit 1) (nat_lit 4) (@Mathlib.Meta.NormNum.IsNNRat.den_nz.{0} Real ec56481_1975_1_53 ec56481_1975_1_228 (nat_lit 1) (nat_lit 4) ec56481_1975_1_359)) (@Eq.refl.{1} Nat (Nat.mul (nat_lit 4) (nat_lit 1))) ec56481_1975_1_22))))) (ec56481_1975_1_10 (ec56481_1975_1_413 g)) (ec56481_1975_1_439 g)) (ec56481_1975_1_17 ec56481_1975_1_255) (ec56481_1975_1_439 g))))

theorem ec56481_1975_1_563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 49)) ec56481_1975_1_380) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_380 Bool.false (nat_lit 49) (ec56481_1975_1_500 g (ec56481_1975_1_220 g) (ec56481_1975_1_42 g) ec56481_1975_1_282 ec56481_1975_1_275 (ec56481_1975_1_493 g ec56481_1975_1_150 (ec56481_1975_1_220 g) (ec56481_1975_1_456 g) (ec56481_1975_1_536 g)) (ec56481_1975_1_498 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_256 (nat_lit 1000) (ec56481_1975_1_542 g)) (ec56481_1975_1_344 g))

theorem ec56481_1975_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_110 g) (ec56481_1975_1_234 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (@Eq.{1} Real (ec56481_1975_1_110 g) (ec56481_1975_1_234 g)) (ec56481_1975_1_562 g)

theorem ec56481_1975_1_565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 65534)) ec56481_1975_1_384) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_384 Bool.false (nat_lit 65534) (ec56481_1975_1_521 g (ec56481_1975_1_37 g) (ec56481_1975_1_316 g) ec56481_1975_1_267 ec56481_1975_1_292 (ec56481_1975_1_519 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_258 (nat_lit 100000) (ec56481_1975_1_515 g ec56481_1975_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_447 g) (ec56481_1975_1_541 g))) (ec56481_1975_1_510 g ec56481_1975_1_153 (ec56481_1975_1_316 g) (ec56481_1975_1_470 g) (ec56481_1975_1_532 g)) (ec56481_1975_1_434 g))

theorem ec56481_1975_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261091424052324715264) ec56481_1975_1_189 (Nat.add (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) (Nat.mul (Nat.succ n) (Nat.add (ec56481_1975_1_191 ec56481_1975_1_173) ec56481_1975_1_240)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1975_1_38 g) (ec56481_1975_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) (ec56481_1975_1_38 g) (ec56481_1975_1_310 g) ec56481_1975_1_240 (ec56481_1975_1_191 ec56481_1975_1_173) (ec56481_1975_1_550 g) (ec56481_1975_1_515 g ec56481_1975_1_173 (ec56481_1975_1_310 g) (ec56481_1975_1_486 g) (ec56481_1975_1_528 g))

theorem ec56481_1975_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261091424052324715264) ec56481_1975_1_189 (Nat.add (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (ec56481_1975_1_191 ec56481_1975_1_173) ec56481_1975_1_240)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1975_1_38 g) (ec56481_1975_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_566 g (nat_lit 0)

theorem ec56481_1975_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1975_1_38 g) (ec56481_1975_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_567 g (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_1975_1_569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Prop (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_203 (ec56481_1975_1_110 g))) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_203 (ec56481_1975_1_234 g))) (ec56481_1975_1_297 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec56481_1975_1_19 (ec56481_1975_1_110 g) (ec56481_1975_1_234 g) (fun (_a : Real) ↦ ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_203 _a)) (ec56481_1975_1_297 g)) (ec56481_1975_1_564 g)

theorem ec56481_1975_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Prop (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (@Eq.{1} Prop (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g))) (ec56481_1975_1_569 g)

theorem ec56481_1975_1_571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_294 g) ec56481_1975_1_83) (Nat.add ec56481_1975_1_313 ec56481_1975_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1975_1_511 g) (ec56481_1975_1_294 g) ec56481_1975_1_83 ec56481_1975_1_313 ec56481_1975_1_214 (ec56481_1975_1_510 g ec56481_1975_1_178 (ec56481_1975_1_294 g) (ec56481_1975_1_490 g) (ec56481_1975_1_514 g)) (ec56481_1975_1_522 g ec56481_1975_1_60 ec56481_1975_1_199 (nat_lit 1048576) (ec56481_1975_1_557 g))

theorem ec56481_1975_1_573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g) → ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g)) (ec56481_1975_1_570 g)

theorem ec56481_1975_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_392 ec56481_1975_1_444) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_392 ec56481_1975_1_444 Bool.false Bool.false (ec56481_1975_1_565 g)

theorem ec56481_1975_1_575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec56481_1975_1_265 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_246 ec56481_1975_1_256) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_497 g ec56481_1975_1_265 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_246 ec56481_1975_1_256 (ec56481_1975_1_493 g ec56481_1975_1_104 ec56481_1975_1_265 (ec56481_1975_1_411 g) (ec56481_1975_1_543 g)) (ec56481_1975_1_542 g)

theorem ec56481_1975_1_576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_246 ec56481_1975_1_256) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_575 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec56481_1975_1_577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_1975_1_325 g) (ec56481_1975_1_38 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_284 ec56481_1975_1_240) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_520 g (ec56481_1975_1_325 g) (ec56481_1975_1_38 g) ec56481_1975_1_284 ec56481_1975_1_240 (ec56481_1975_1_515 g ec56481_1975_1_149 (ec56481_1975_1_325 g) (ec56481_1975_1_458 g) (ec56481_1975_1_537 g)) (ec56481_1975_1_550 g)

theorem ec56481_1975_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 4949999)) ec56481_1975_1_366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_366 Bool.false (nat_lit 4949999) (ec56481_1975_1_576 g)

theorem ec56481_1975_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_238 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1975_1_39 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_277 ec56481_1975_1_270) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_521 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1975_1_39 g)) (ec56481_1975_1_238 g) ec56481_1975_1_277 ec56481_1975_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_1975_1_511 g) (ec56481_1975_1_39 g) ec56481_1975_1_277 (ec56481_1975_1_522 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_259 (nat_lit 400) (ec56481_1975_1_545 g))) (ec56481_1975_1_510 g ec56481_1975_1_138 (ec56481_1975_1_238 g) (ec56481_1975_1_453 g) (ec56481_1975_1_539 g))

theorem ec56481_1975_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_277 ec56481_1975_1_270) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_581 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1975_1_238 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 400) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1975_1_182 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec56481_1975_1_171 Bool.false (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 400)))))

theorem ec56481_1975_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec56481_1975_1_265 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_249 ec56481_1975_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_520 g ec56481_1975_1_265 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_249 ec56481_1975_1_259 (ec56481_1975_1_515 g ec56481_1975_1_94 ec56481_1975_1_265 (ec56481_1975_1_432 g) (ec56481_1975_1_544 g)) (ec56481_1975_1_545 g)

theorem ec56481_1975_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_249 ec56481_1975_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_584 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec56481_1975_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_429 g) (Nat.add ec56481_1975_1_260 ec56481_1975_1_176) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1975_1_429 g) ec56481_1975_1_260 ec56481_1975_1_176 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1975_1_429 g) (ec56481_1975_1_295 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_279 g) ec56481_1975_1_60) ec56481_1975_1_142 ec56481_1975_1_181 (ec56481_1975_1_426 g ec56481_1975_1_54 (ec56481_1975_1_295 g) (ec56481_1975_1_328 g) (ec56481_1975_1_430 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1975_1_429 g) (ec56481_1975_1_279 g) ec56481_1975_1_60 ec56481_1975_1_123 ec56481_1975_1_103 (ec56481_1975_1_508 g) (ec56481_1975_1_428 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec56481_1975_1_507 g))) (ec56481_1975_1_232 g).2.1) (ec56481_1975_1_559 g)

theorem ec56481_1975_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_286 g) (ec56481_1975_1_236 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_210 ec56481_1975_1_271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_500 g (ec56481_1975_1_286 g) (ec56481_1975_1_236 g) ec56481_1975_1_210 ec56481_1975_1_271 (ec56481_1975_1_493 g ec56481_1975_1_27 (ec56481_1975_1_286 g) ec56481_1975_1_124 (ec56481_1975_1_552 g)) (ec56481_1975_1_492 g ec56481_1975_1_136 (ec56481_1975_1_236 g) (ec56481_1975_1_446 g) (ec56481_1975_1_538 g))

theorem ec56481_1975_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_210 ec56481_1975_1_271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_587 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec56481_1975_1_279 g) (ec56481_1975_1_222 g) ((ec56481_1975_1_263 g).2.2.2 (ec56481_1975_1_340 g)))

theorem ec56481_1975_1_589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec56481_1975_1_378) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_378 Bool.false (nat_lit 65535) (ec56481_1975_1_582 g)

theorem ec56481_1975_1_590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_371 ec56481_1975_1_445) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_371 ec56481_1975_1_445 Bool.false Bool.false (ec56481_1975_1_580 g)

theorem ec56481_1975_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_254 g) (ec56481_1975_1_238 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_273 ec56481_1975_1_223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_521 g (ec56481_1975_1_238 g) (ec56481_1975_1_254 g) ec56481_1975_1_273 ec56481_1975_1_223 (ec56481_1975_1_515 g ec56481_1975_1_138 (ec56481_1975_1_238 g) (ec56481_1975_1_453 g) (ec56481_1975_1_539 g)) (ec56481_1975_1_510 g ec56481_1975_1_45 (ec56481_1975_1_254 g) (ec56481_1975_1_339 g) (ec56481_1975_1_549 g))

theorem ec56481_1975_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 6527285599)) ec56481_1975_1_365) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_365 Bool.false (nat_lit 6527285599) (ec56481_1975_1_585 g)

theorem ec56481_1975_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_273 ec56481_1975_1_223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_591 g (ec56481_1975_1_244 g).2

theorem ec56481_1975_1_595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 49)) ec56481_1975_1_361) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_361 Bool.false (nat_lit 49) (ec56481_1975_1_588 g)

theorem ec56481_1975_1_596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec56481_1975_1_362) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_362 Bool.false (nat_lit 65535) (ec56481_1975_1_593 g)

theorem ec56481_1975_1_597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_372 ec56481_1975_1_235) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_372 ec56481_1975_1_235 Bool.false Bool.true (ec56481_1975_1_592 g)

theorem ec56481_1975_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1975_1_295 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1975_1_279 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g) (Nat.add ec56481_1975_1_260 ec56481_1975_1_176) (ec56481_1975_1_295 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1975_1_279 g)) (ec56481_1975_1_85 ec56481_1975_1_54) (Nat.mul (nat_lit 2) ec56481_1975_1_107) (ec56481_1975_1_428 g ec56481_1975_1_54 (ec56481_1975_1_295 g) (ec56481_1975_1_328 g) (ec56481_1975_1_430 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1975_1_429 g) (ec56481_1975_1_279 g) ec56481_1975_1_107 (nat_lit 2) (ec56481_1975_1_426 g ec56481_1975_1_16 (ec56481_1975_1_279 g) ec56481_1975_1_120 (ec56481_1975_1_473 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec56481_1975_1_586 g)

theorem ec56481_1975_1_599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_402 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_364 ec56481_1975_1_402) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_364 ec56481_1975_1_402 Bool.false Bool.true (ec56481_1975_1_595 g)

theorem ec56481_1975_1_600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec56481_1975_1_295 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec56481_1975_1_279 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec56481_1975_1_295 g) (ec56481_1975_1_279 g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1975_1_222 g) (ec56481_1975_1_295 g) (ec56481_1975_1_230 g) (ec56481_1975_1_232 g).1) (ec56481_1975_1_598 g)

theorem ec56481_1975_1_601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_397 ec56481_1975_1_400) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_397 ec56481_1975_1_400 Bool.false Bool.false (ec56481_1975_1_517 g ec56481_1975_1_391 Bool.false (nat_lit 65534) (ec56481_1975_1_521 g (ec56481_1975_1_316 g) (ec56481_1975_1_325 g) ec56481_1975_1_293 ec56481_1975_1_285 (ec56481_1975_1_515 g ec56481_1975_1_153 (ec56481_1975_1_316 g) (ec56481_1975_1_470 g) (ec56481_1975_1_532 g)) (ec56481_1975_1_510 g ec56481_1975_1_149 (ec56481_1975_1_325 g) (ec56481_1975_1_458 g) (ec56481_1975_1_537 g)) (ec56481_1975_1_323 g))) (ec56481_1975_1_521 g (ec56481_1975_1_294 g) (ec56481_1975_1_310 g) ec56481_1975_1_311 ec56481_1975_1_301 (ec56481_1975_1_515 g ec56481_1975_1_178 (ec56481_1975_1_294 g) (ec56481_1975_1_490 g) (ec56481_1975_1_514 g)) (ec56481_1975_1_510 g ec56481_1975_1_173 (ec56481_1975_1_310 g) (ec56481_1975_1_486 g) (ec56481_1975_1_528 g)) (ec56481_1975_1_298 g).2)

theorem ec56481_1975_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_367 ec56481_1975_1_382) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_367 ec56481_1975_1_382 Bool.false Bool.false (ec56481_1975_1_596 g)

theorem ec56481_1975_1_603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_1975_1_265 ec56481_1975_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_212 ec56481_1975_1_247) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_502 g ec56481_1975_1_86 ec56481_1975_1_265 ec56481_1975_1_212 ec56481_1975_1_247 (ec56481_1975_1_503 g ec56481_1975_1_60 ec56481_1975_1_201 (nat_lit 10000000000) (ec56481_1975_1_493 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198000000039801800)) (ec56481_1975_1_554 g))) (ec56481_1975_1_492 g ec56481_1975_1_104 ec56481_1975_1_265 (ec56481_1975_1_411 g) (ec56481_1975_1_543 g))

theorem ec56481_1975_1_604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_254 g) (ec56481_1975_1_38 g))) (Nat.add ec56481_1975_1_225 ec56481_1975_1_237) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_1975_1_511 g) (ec56481_1975_1_254 g) (ec56481_1975_1_38 g) ec56481_1975_1_225 ec56481_1975_1_237 (ec56481_1975_1_515 g ec56481_1975_1_45 (ec56481_1975_1_254 g) (ec56481_1975_1_339 g) (ec56481_1975_1_549 g)) (ec56481_1975_1_515 g ec56481_1975_1_74 (ec56481_1975_1_38 g) (ec56481_1975_1_417 g) (ec56481_1975_1_547 g))

theorem ec56481_1975_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_212 ec56481_1975_1_247) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_603 g ec56481_1975_1_377

theorem ec56481_1975_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_496 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_286 g) ec56481_1975_1_190) (Nat.add ec56481_1975_1_207 ec56481_1975_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_499 g (ec56481_1975_1_286 g) ec56481_1975_1_190 ec56481_1975_1_207 ec56481_1975_1_251 (ec56481_1975_1_492 g ec56481_1975_1_27 (ec56481_1975_1_286 g) ec56481_1975_1_124 (ec56481_1975_1_552 g)) (ec56481_1975_1_551 g)

theorem ec56481_1975_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 4949999)) ec56481_1975_1_347) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_347 Bool.false (nat_lit 4949999) (ec56481_1975_1_605 g)

theorem ec56481_1975_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1975_1_511 g) (ec56481_1975_1_299 g) ec56481_1975_1_211 → @Eq.{1} Real (ec56481_1975_1_299 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_254 g) (ec56481_1975_1_38 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_350 ec56481_1975_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_521 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_254 g) (ec56481_1975_1_38 g)) (ec56481_1975_1_299 g) ec56481_1975_1_350 ec56481_1975_1_211 (ec56481_1975_1_604 g)

theorem ec56481_1975_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_1975_1_265 ec56481_1975_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_213 ec56481_1975_1_250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_521 g ec56481_1975_1_86 ec56481_1975_1_265 ec56481_1975_1_213 ec56481_1975_1_250 (ec56481_1975_1_519 g ec56481_1975_1_60 ec56481_1975_1_197 (nat_lit 10000000000) (ec56481_1975_1_515 g (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261091424052324715264)) (ec56481_1975_1_556 g))) (ec56481_1975_1_510 g ec56481_1975_1_94 ec56481_1975_1_265 (ec56481_1975_1_432 g) (ec56481_1975_1_544 g))

theorem ec56481_1975_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1975_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1975_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_248 ec56481_1975_1_208) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_504 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1975_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1975_1_60) ec56481_1975_1_248 ec56481_1975_1_208 (ec56481_1975_1_503 g ec56481_1975_1_180 ec56481_1975_1_242 (nat_lit 100) (ec56481_1975_1_493 g ec56481_1975_1_70 ec56481_1975_1_180 (ec56481_1975_1_363 g) (ec56481_1975_1_546 g))) (ec56481_1975_1_498 g ec56481_1975_1_60 ec56481_1975_1_195 (nat_lit 70) (ec56481_1975_1_555 g))

theorem ec56481_1975_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_248 ec56481_1975_1_208) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_610 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_1975_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_213 ec56481_1975_1_250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_609 g ec56481_1975_1_377

theorem ec56481_1975_1_613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_358 ec56481_1975_1_399) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_358 ec56481_1975_1_399 Bool.false Bool.false (ec56481_1975_1_607 g)

theorem ec56481_1975_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_1975_1_38 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_304 g) ec56481_1975_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_227 ec56481_1975_1_383) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_497 g (ec56481_1975_1_38 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_304 g) ec56481_1975_1_190) ec56481_1975_1_227 ec56481_1975_1_383 (ec56481_1975_1_493 g ec56481_1975_1_58 (ec56481_1975_1_38 g) (ec56481_1975_1_336 g) (ec56481_1975_1_548 g)) (ec56481_1975_1_499 g (ec56481_1975_1_304 g) ec56481_1975_1_190 ec56481_1975_1_312 ec56481_1975_1_251 (ec56481_1975_1_492 g ec56481_1975_1_177 (ec56481_1975_1_304 g) (ec56481_1975_1_487 g) (ec56481_1975_1_494 g)) (ec56481_1975_1_551 g))

theorem ec56481_1975_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 6527285599)) ec56481_1975_1_343) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_343 Bool.false (nat_lit 6527285599) (ec56481_1975_1_612 g)

theorem ec56481_1975_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1975_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_286 g) ec56481_1975_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_314 ec56481_1975_1_342) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_504 g (ec56481_1975_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_286 g) ec56481_1975_1_190) ec56481_1975_1_314 ec56481_1975_1_342 (ec56481_1975_1_493 g ec56481_1975_1_177 (ec56481_1975_1_304 g) (ec56481_1975_1_487 g) (ec56481_1975_1_494 g)) (ec56481_1975_1_606 g)

theorem ec56481_1975_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_360 ec56481_1975_1_452) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_360 ec56481_1975_1_452 Bool.false Bool.false (ec56481_1975_1_615 g)

theorem ec56481_1975_1_618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec56481_1975_1_299 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_294 g) ec56481_1975_1_83) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_224 ec56481_1975_1_373) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_516 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec56481_1975_1_299 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_294 g) ec56481_1975_1_83) ec56481_1975_1_224 ec56481_1975_1_373 (ec56481_1975_1_519 g (ec56481_1975_1_299 g) ec56481_1975_1_215 (nat_lit 65536) (ec56481_1975_1_515 g ec56481_1975_1_35 (ec56481_1975_1_299 g) ec56481_1975_1_121 (ec56481_1975_1_553 g))) (ec56481_1975_1_571 g)

theorem ec56481_1975_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_387 ec56481_1975_1_385) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_558 g (ec56481_1975_1_563 g)

theorem ec56481_1975_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_358 ec56481_1975_1_399) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_613 g (ec56481_1975_1_501 g ec56481_1975_1_398 Bool.false (nat_lit 49) (ec56481_1975_1_502 g (ec56481_1975_1_316 g) (ec56481_1975_1_325 g) ec56481_1975_1_302 ec56481_1975_1_289 (ec56481_1975_1_493 g ec56481_1975_1_167 (ec56481_1975_1_316 g) (ec56481_1975_1_472 g) (ec56481_1975_1_527 g)) (ec56481_1975_1_492 g ec56481_1975_1_157 (ec56481_1975_1_325 g) (ec56481_1975_1_465 g) (ec56481_1975_1_531 g)) (ec56481_1975_1_323 g)))

theorem ec56481_1975_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_1975_1_299 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_254 g) (ec56481_1975_1_38 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_350 ec56481_1975_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_608 g (ec56481_1975_1_510 g ec56481_1975_1_35 (ec56481_1975_1_299 g) ec56481_1975_1_121 (ec56481_1975_1_553 g))

theorem ec56481_1975_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_372 ec56481_1975_1_235) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_597 g (ec56481_1975_1_517 g ec56481_1975_1_209 Bool.true (nat_lit 65272855999998951423) (ec56481_1975_1_516 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1975_1_60 (nat_lit 0) ec56481_1975_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1975_1_511 g)) (ec56481_1975_1_557 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec56481_1975_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_420 ec56481_1975_1_462) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_420 ec56481_1975_1_462 Bool.true Bool.false (ec56481_1975_1_623 g)

theorem ec56481_1975_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_233 ec56481_1975_1_348) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_233 ec56481_1975_1_348 Bool.true Bool.true (ec56481_1975_1_501 g ec56481_1975_1_218 Bool.true (nat_lit 49499999999999929) (ec56481_1975_1_504 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1975_1_60 (nat_lit 0) ec56481_1975_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1975_1_496 g)) (ec56481_1975_1_555 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec56481_1975_1_611 g)

theorem ec56481_1975_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_367 ec56481_1975_1_382) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_602 g (ec56481_1975_1_589 g)

theorem ec56481_1975_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_396 ec56481_1975_1_449) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_396 ec56481_1975_1_449 Bool.false Bool.false (ec56481_1975_1_501 g ec56481_1975_1_390 Bool.false (nat_lit 49) (ec56481_1975_1_502 g (ec56481_1975_1_37 g) (ec56481_1975_1_316 g) ec56481_1975_1_268 ec56481_1975_1_305 (ec56481_1975_1_503 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_257 (nat_lit 100000) (ec56481_1975_1_493 g ec56481_1975_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_443 g) (ec56481_1975_1_540 g))) (ec56481_1975_1_492 g ec56481_1975_1_167 (ec56481_1975_1_316 g) (ec56481_1975_1_472 g) (ec56481_1975_1_527 g)) (ec56481_1975_1_434 g))) (ec56481_1975_1_620 g)

theorem ec56481_1975_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_314 ec56481_1975_1_342) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_616 g (ec56481_1975_1_600 g)

theorem ec56481_1975_1_632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_360 ec56481_1975_1_452) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_617 g (ec56481_1975_1_601 g)

theorem ec56481_1975_1_633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 49)) ec56481_1975_1_422) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_422 Bool.true (nat_lit 49) (ec56481_1975_1_631 g)

theorem ec56481_1975_1_634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_471 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_464 ec56481_1975_1_471) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_464 ec56481_1975_1_471 Bool.false Bool.true (ec56481_1975_1_630 g)

theorem ec56481_1975_1_635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_425 ec56481_1975_1_431) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_425 ec56481_1975_1_431 Bool.true Bool.false (ec56481_1975_1_633 g)

theorem ec56481_1975_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_371 ec56481_1975_1_445) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_590 g (ec56481_1975_1_621 g)

theorem ec56481_1975_1_637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_392 ec56481_1975_1_444) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_574 g (ec56481_1975_1_629 g)

theorem ec56481_1975_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_469 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_461 ec56481_1975_1_469) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_461 ec56481_1975_1_469 Bool.false Bool.true (ec56481_1975_1_637 g)

theorem ec56481_1975_1_639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_364 ec56481_1975_1_402) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_599 g (ec56481_1975_1_628 g)

theorem ec56481_1975_1_640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_448 ec56481_1975_1_460) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_448 ec56481_1975_1_460 Bool.true Bool.false (ec56481_1975_1_639 g)

theorem ec56481_1975_1_642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_420 ec56481_1975_1_462) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_626 g (ec56481_1975_1_632 g)

theorem ec56481_1975_1_643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_513 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_485 ec56481_1975_1_513 Bool.true Bool.true (ec56481_1975_1_642 g)

theorem ec56481_1975_1_645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_448 ec56481_1975_1_460) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_640 g (ec56481_1975_1_636 g)

theorem ec56481_1975_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_523 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_488 ec56481_1975_1_523) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_488 ec56481_1975_1_523 Bool.true Bool.true (ec56481_1975_1_645 g)

@[reducible] noncomputable def ec56481_2270_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78

@[reducible] noncomputable def ec56481_2270_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78

@[reducible] noncomputable def ec56481_2270_1_82 :
    Nat :=
  ec56481_2270_1_80 (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_84 :
    Nat :=
  ec56481_2270_1_81 (nat_lit 1)

theorem ec56481_2270_1_90 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_2270_1_83 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_2270_1_83 g))) (ec56481_2270_1_83 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_2270_1_83 g)

theorem ec56481_2270_1_95 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_2270_1_83 g))) (ec56481_2270_1_83 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_2270_1_90 g).2

@[reducible] noncomputable def ec56481_2270_1_96 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_2270_1_84

@[reducible] noncomputable def ec56481_2270_1_97 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_2

@[reducible] noncomputable def ec56481_2270_1_98 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_2270_1_84

@[reducible] noncomputable def ec56481_2270_1_100 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_2

@[reducible] noncomputable def ec56481_2270_1_102 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_2270_1_82

@[reducible] noncomputable def ec56481_2270_1_105 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_29

@[reducible] noncomputable def ec56481_2270_1_106 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_2270_1_100

@[reducible] noncomputable def ec56481_2270_1_107 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_29

@[reducible] noncomputable def ec56481_2270_1_109 :
    Nat :=
  Nat.mul (nat_lit 595) ec56481_2270_1_97

@[reducible] noncomputable def ec56481_2270_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25497599999999940429)) ec56481_2270_1_98

theorem ec56481_2270_1_118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_94 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_94 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_2270_1_94 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_2270_1_94 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_94 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_94 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_94 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_94 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_94 g) → @LE.le.{0} Real Real.instLE (ec56481_2270_1_94 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_94 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_94 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_2270_1_123 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_37

@[reducible] noncomputable def ec56481_2270_1_125 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_37

@[reducible] noncomputable def ec56481_2270_1_131 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_45

@[reducible] noncomputable def ec56481_2270_1_132 :
    Nat :=
  Nat.mul (nat_lit 100000) ec56481_2270_1_125

@[reducible] noncomputable def ec56481_2270_1_133 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_45

@[reducible] noncomputable def ec56481_2270_1_134 :
    Nat :=
  Nat.mul (nat_lit 400) ec56481_2270_1_123

@[reducible] noncomputable def ec56481_2270_1_135 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_46

@[reducible] noncomputable def ec56481_2270_1_137 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_46

@[reducible] noncomputable def ec56481_2270_1_147 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_51

@[reducible] noncomputable def ec56481_2270_1_150 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_51

@[reducible] noncomputable def ec56481_2270_1_153 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_53

@[reducible] noncomputable def ec56481_2270_1_155 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_53

theorem ec56481_2270_1_158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_2270_1_156 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_2270_1_156 g))) (ec56481_2270_1_156 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_2270_1_156 g)

theorem ec56481_2270_1_159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_2270_1_156 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_2270_1_158 g).1

@[reducible] noncomputable def ec56481_2270_1_162 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_56

@[reducible] noncomputable def ec56481_2270_1_163 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_56

@[reducible] noncomputable def ec56481_2270_1_165 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_58

@[reducible] noncomputable def ec56481_2270_1_167 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_58

@[reducible] noncomputable def ec56481_2270_1_169 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_66

@[reducible] noncomputable def ec56481_2270_1_172 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_66

@[reducible] noncomputable def ec56481_2270_1_174 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_73

@[reducible] noncomputable def ec56481_2270_1_176 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_73

@[reducible] noncomputable def ec56481_2270_1_178 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_75

@[reducible] noncomputable def ec56481_2270_1_180 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_75

@[reducible] noncomputable def ec56481_2270_1_182 :
    Nat :=
  ec56481_2270_1_81 ec56481_2270_1_77

@[reducible] noncomputable def ec56481_2270_1_183 :
    Nat :=
  ec56481_2270_1_80 ec56481_2270_1_77

@[reducible] noncomputable def ec56481_2270_1_185 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_2270_1_178

@[reducible] noncomputable def ec56481_2270_1_188 :
    Nat :=
  Nat.mul (nat_lit 256) ec56481_2270_1_183

@[reducible] noncomputable def ec56481_2270_1_195 :
    Nat :=
  Nat.add ec56481_2270_1_102 ec56481_2270_1_105

theorem ec56481_2270_1_196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_2270_1_118 g).1 (ec56481_2270_1_90 g).1

@[reducible] noncomputable def ec56481_2270_1_197 :
    Nat :=
  Nat.add ec56481_2270_1_106 ec56481_2270_1_96

@[reducible] noncomputable def ec56481_2270_1_200 :
    Nat :=
  ec56481_2270_1_3 ec56481_2270_1_195

@[reducible] noncomputable def ec56481_2270_1_201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 850)) ec56481_2270_1_197

@[reducible] noncomputable def ec56481_2270_1_204 :
    Nat :=
  Nat.add ec56481_2270_1_107 ec56481_2270_1_123

@[reducible] noncomputable def ec56481_2270_1_207 :
    Nat :=
  ec56481_2270_1_3 ec56481_2270_1_204

@[reducible] noncomputable def ec56481_2270_1_213 :
    Nat :=
  Nat.add ec56481_2270_1_132 ec56481_2270_1_137

@[reducible] noncomputable def ec56481_2270_1_214 :
    Nat :=
  Nat.add ec56481_2270_1_135 ec56481_2270_1_131

@[reducible] noncomputable def ec56481_2270_1_215 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_214

@[reducible] noncomputable def ec56481_2270_1_216 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_213

@[reducible] noncomputable def ec56481_2270_1_217 :
    Nat :=
  Nat.add ec56481_2270_1_133 ec56481_2270_1_162

@[reducible] noncomputable def ec56481_2270_1_218 :
    Nat :=
  Nat.add ec56481_2270_1_180 ec56481_2270_1_97

@[reducible] noncomputable def ec56481_2270_1_221 :
    Nat :=
  Nat.add ec56481_2270_1_134 ec56481_2270_1_165

@[reducible] noncomputable def ec56481_2270_1_222 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_217

@[reducible] noncomputable def ec56481_2270_1_228 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_218

@[reducible] noncomputable def ec56481_2270_1_229 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_221

@[reducible] noncomputable def ec56481_2270_1_230 :
    Nat :=
  Nat.add ec56481_2270_1_153 ec56481_2270_1_163

@[reducible] noncomputable def ec56481_2270_1_234 :
    Nat :=
  Nat.add ec56481_2270_1_150 ec56481_2270_1_172

@[reducible] noncomputable def ec56481_2270_1_235 :
    Nat :=
  Nat.add ec56481_2270_1_167 ec56481_2270_1_155

@[reducible] noncomputable def ec56481_2270_1_236 :
    Nat :=
  Nat.add ec56481_2270_1_188 ec56481_2270_1_109

@[reducible] noncomputable def ec56481_2270_1_240 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_234

@[reducible] noncomputable def ec56481_2270_1_241 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_235

@[reducible] noncomputable def ec56481_2270_1_244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec56481_2270_1_236

@[reducible] noncomputable def ec56481_2270_1_249 :
    Nat :=
  Nat.add ec56481_2270_1_169 ec56481_2270_1_174

@[reducible] noncomputable def ec56481_2270_1_251 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_249

@[reducible] noncomputable def ec56481_2270_1_253 :
    Nat :=
  Nat.add ec56481_2270_1_116 ec56481_2270_1_201

@[reducible] noncomputable def ec56481_2270_1_254 :
    Nat :=
  Nat.add ec56481_2270_1_185 ec56481_2270_1_182

@[reducible] noncomputable def ec56481_2270_1_259 :
    Nat :=
  Nat.add ec56481_2270_1_230 ec56481_2270_1_147

@[reducible] noncomputable def ec56481_2270_1_260 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_259

@[reducible] noncomputable def ec56481_2270_1_263 :
    Nat :=
  Nat.add ec56481_2270_1_207 ec56481_2270_1_200

@[reducible] noncomputable def ec56481_2270_1_271 :
    Nat :=
  Nat.add ec56481_2270_1_215 ec56481_2270_1_216

@[reducible] noncomputable def ec56481_2270_1_272 :
    Nat :=
  Nat.add ec56481_2270_1_176 ec56481_2270_1_254

@[reducible] noncomputable def ec56481_2270_1_273 :
    Nat :=
  ec56481_2270_1_11 ec56481_2270_1_272

@[reducible] noncomputable def ec56481_2270_1_275 :
    Nat :=
  Nat.add ec56481_2270_1_228 ec56481_2270_1_222

@[reducible] noncomputable def ec56481_2270_1_278 :
    Nat :=
  Nat.add ec56481_2270_1_241 ec56481_2270_1_229

@[reducible] noncomputable def ec56481_2270_1_282 :
    Nat :=
  Nat.add ec56481_2270_1_244 ec56481_2270_1_253

@[reducible] noncomputable def ec56481_2270_1_286 :
    Nat :=
  Nat.add ec56481_2270_1_240 ec56481_2270_1_260

@[reducible] noncomputable def ec56481_2270_1_289 :
    Nat :=
  Nat.add ec56481_2270_1_251 ec56481_2270_1_273

@[reducible] noncomputable def ec56481_2270_1_293 :
    Nat :=
  Nat.add ec56481_2270_1_263 ec56481_2270_1_271

@[reducible] noncomputable def ec56481_2270_1_299 :
    Nat :=
  Nat.add ec56481_2270_1_275 ec56481_2270_1_286

@[reducible] noncomputable def ec56481_2270_1_303 :
    Nat :=
  Nat.add ec56481_2270_1_278 ec56481_2270_1_289

@[reducible] noncomputable def ec56481_2270_1_307 :
    Nat :=
  Nat.add ec56481_2270_1_282 ec56481_2270_1_293

theorem ec56481_2270_1_311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_78 (ec56481_2270_1_308 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)

theorem ec56481_2270_1_312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)

theorem ec56481_2270_1_314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)

theorem ec56481_2270_1_315 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)

theorem ec56481_2270_1_316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_2270_1_313 g)

theorem ec56481_2270_1_317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_2270_1_313 g)

theorem ec56481_2270_1_319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_2270_1_313 g)

@[reducible] noncomputable def ec56481_2270_1_341 :
    Nat :=
  Nat.add ec56481_2270_1_303 ec56481_2270_1_299

theorem ec56481_2270_1_343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_77 (ec56481_2270_1_305 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_77 ec56481_2270_1_17 (ec56481_2270_1_305 g) (ec56481_2270_1_311 g)

theorem ec56481_2270_1_345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_75 (ec56481_2270_1_302 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_75 ec56481_2270_1_23 (ec56481_2270_1_302 g) (ec56481_2270_1_343 g)

theorem ec56481_2270_1_347 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_73 (ec56481_2270_1_301 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_73 ec56481_2270_1_24 (ec56481_2270_1_301 g) (ec56481_2270_1_345 g)

theorem ec56481_2270_1_349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_66 (ec56481_2270_1_298 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_66 ec56481_2270_1_67 (ec56481_2270_1_298 g) (ec56481_2270_1_347 g)

theorem ec56481_2270_1_351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_58 (ec56481_2270_1_295 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_58 (ec56481_2270_1_83 g) (ec56481_2270_1_295 g) (ec56481_2270_1_349 g)

@[reducible] noncomputable def ec56481_2270_1_570 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ z i t

@[reducible] noncomputable def ec56481_2270_1_571 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t

@[reducible] noncomputable def ec56481_2270_1_572 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_40 (ec56481_2270_1_571 g t)

@[reducible] noncomputable def ec56481_2270_1_573 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_40 (ec56481_2270_1_570 g z i t)

@[reducible] noncomputable def ec56481_2270_1_574 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (i : Fin (ec56481_2270_1_6 g)) → Decidable (@Eq.{1} (Fin (ec56481_2270_1_6 g)) i (ec56481_2270_1_232 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_22 g i (ec56481_2270_1_232 g)

@[reducible] noncomputable def ec56481_2270_1_575 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)

@[reducible] noncomputable def ec56481_2270_1_576 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Int → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_10 (ec56481_2270_1_575 g f i)

@[reducible] noncomputable def ec56481_2270_1_577 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_572 g t (ec56481_2270_1_571 g t)

@[reducible] noncomputable def ec56481_2270_1_578 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_573 g z i t (ec56481_2270_1_571 g t)

@[reducible] noncomputable def ec56481_2270_1_579 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @ec56481_2270_1_19 g (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_574 g i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (z i)

@[reducible] noncomputable def ec56481_2270_1_580 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_579 g z i t

@[reducible] noncomputable def ec56481_2270_1_581 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_40 (ec56481_2270_1_580 g z i t)

@[reducible] noncomputable def ec56481_2270_1_583 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_581 g z i t (ec56481_2270_1_571 g t)

@[reducible] noncomputable def ec56481_2270_1_588 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @Eq.{1} Prop (ec56481_2270_1_576 g f i (ec56481_2270_1_583 g z i t))

@[reducible] noncomputable def ec56481_2270_1_589 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Int → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_576 g f i

@[reducible] noncomputable def ec56481_2270_1_590 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_578 g z i t

@[reducible] noncomputable def ec56481_2270_1_591 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_571 g t

@[reducible] noncomputable def ec56481_2270_1_592 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_2270_1_577 g t

@[reducible] noncomputable def ec56481_2270_1_593 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Int → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_576 g f i

@[reducible] noncomputable def ec56481_2270_1_594 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (i : Fin (ec56481_2270_1_6 g)) → Decidable (@Eq.{1} (Fin (ec56481_2270_1_6 g)) i (ec56481_2270_1_232 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_22 g i (ec56481_2270_1_232 g)

@[reducible] noncomputable def ec56481_2270_1_595 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @ec56481_2270_1_19 g (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_594 g i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (z i)

@[reducible] noncomputable def ec56481_2270_1_596 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ Real.log (ec56481_2270_1_4 (f i))

@[reducible] noncomputable def ec56481_2270_1_597 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ Real.log (ec56481_2270_1_4 (f i))

namespace Labels

variable {g} (v : g.Labels)

section

@[reducible] noncomputable def ec56481_3462_1_2 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec56481_3462_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec56481_3462_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec56481_3462_1_27 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec56481_3462_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec56481_3462_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139888) (nat_lit 1) ec56481_3462_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139888))

theorem ec56481_3462_1_32 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_3462_1_14)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_3462_1_14)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec56481_3462_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_3462_1_14) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_3462_1_14 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec56481_3462_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_3462_1_30 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_3462_1_14

@[reducible] noncomputable def ec56481_3462_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec56481_3462_1_37 g)

@[reducible] noncomputable def ec56481_3462_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) ec56481_3462_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139888) ec56481_3462_1_0 ec56481_3462_1_42 ec56481_3462_1_28

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

lemma margin_pos : 0 < g.margin := by unfold margin; have := g.C_pos; positivity

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


