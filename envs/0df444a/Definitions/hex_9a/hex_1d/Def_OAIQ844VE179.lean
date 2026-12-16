-- Prove2me | Definitions.hex_9a.hex_1d.Def_OAIQ844VE179
-- name    : OAIQ844VE179
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:25.111311+00:00
-- url     : https://prove2.me/theorems/9a1dfd04-f4d0-581b-82c5-2c7fbcc8312a
-- title:
--   Definitions bundle OAIQ844VE179 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 708 declarations of OpenAI's Lean: 553 definitions and 155 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_296`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_317`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_355`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_361`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_364`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_369`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_373`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_374`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_400`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_404`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_405`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_412`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_417`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_422`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_443`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_452`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_454`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_456` and 513 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE154`, `OAIQ844VE157`, `OAIQ844VE158`, `OAIQ844VE159`, `OAIQ844VE160` and `OAIQ844VE161` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE192`, `OAIQ844VE194`, `OAIQ844VE197`, `OAIQ844VE198` and `OAIQ844VE199`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_c5.hex_59.Def_OAIQ844VE157
import Definitions.hex_52.hex_52.Def_OAIQ844VE158
import Definitions.hex_f7.hex_c9.Def_OAIQ844VE159
import Definitions.hex_a5.hex_c3.Def_OAIQ844VE160
import Definitions.hex_02.hex_43.Def_OAIQ844VE161

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

lemma atom_avoid (b : M S → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ exp (H / c)) (h : b ⬝ᵥ atom S S.z₀ = 0) :
    b = 0 := by
  rw [atom, dotProduct_smul, smul_eq_mul, ← eval_fromCoeffs] at h
  have hz := (mul_eq_zero.mp h).resolve_left S.hb
  have deg := totalDegree_fromCoeffs b
  suffices fromCoeffs b = 0 by
    rw [← coeffVec_fromCoeffs b, this, map_zero]
  by_contra hn
  refine S.avoid _ hn ?_ ?_ hz
  · exact (Nat.cast_le.mpr deg).trans ((Nat.floor_le g.cut_nonneg).trans g.hD)
  intro i
  by_cases hi : i ∈ (fromCoeffs b).support
  · let m : M S := ⟨i, (MvPolynomial.le_totalDegree hi).trans deg⟩
    change |(↑(coeffVec _ (fromCoeffs b) m) : ℝ)| ≤ _
    rw [coeffVec_fromCoeffs]
    exact hb m
  · rw [MvPolynomial.notMem_support_iff.mp hi, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_132

omit g in
@[reducible] noncomputable def ec27162_7006_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_132

omit g in
@[reducible] noncomputable def ec27162_7006_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_188 :
    Nat :=
  ec27162_7006_1_176 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_210 :
    Nat :=
  ec27162_7006_1_162 (nat_lit 1)

omit g in
theorem ec27162_7006_1_213 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec27162_7006_1_131

omit g in
@[reducible] noncomputable def ec27162_7006_1_230 :
    Nat :=
  ec27162_7006_1_159 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_252

omit g in
@[reducible] noncomputable def ec27162_7006_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_215

omit g in
@[reducible] noncomputable def ec27162_7006_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_215

omit g in
@[reducible] noncomputable def ec27162_7006_1_300 :
    Nat :=
  ec27162_7006_1_162 ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_308 :
    Nat :=
  ec27162_7006_1_158 ec27162_7006_1_35

omit g in
@[reducible] noncomputable def ec27162_7006_1_317 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_208

omit g in
@[reducible] noncomputable def ec27162_7006_1_318 :
    Nat :=
  Nat.mul (nat_lit 28429) ec27162_7006_1_188

omit g in
@[reducible] noncomputable def ec27162_7006_1_319 :
    Nat :=
  ec27162_7006_1_274 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_325 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_7006_1_210

omit g in
@[reducible] noncomputable def ec27162_7006_1_329 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_203

omit g in
@[reducible] noncomputable def ec27162_7006_1_331 :
    Nat :=
  Nat.mul (nat_lit 4294967296) ec27162_7006_1_245

omit g in
@[reducible] noncomputable def ec27162_7006_1_338 :
    Nat :=
  ec27162_7006_1_262 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_343 :
    Nat :=
  ec27162_7006_1_294 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_351 :
    Nat :=
  ec27162_7006_1_296 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_353 :
    Nat :=
  ec27162_7006_1_288 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_355 :
    Nat :=
  ec27162_7006_1_155 ec27162_7006_1_35

omit g in
@[reducible] noncomputable def ec27162_7006_1_361 :
    Nat :=
  ec27162_7006_1_182 ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_364 :
    Nat :=
  ec27162_7006_1_178 ec27162_7006_1_13

omit g in
@[reducible] noncomputable def ec27162_7006_1_369 :
    Nat :=
  Nat.mul (nat_lit 1501824) ec27162_7006_1_240

omit g in
@[reducible] noncomputable def ec27162_7006_1_373 :
    Nat :=
  ec27162_7006_1_159 ec27162_7006_1_33

omit g in
@[reducible] noncomputable def ec27162_7006_1_374 :
    Nat :=
  ec27162_7006_1_256 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_379 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_230

omit g in
@[reducible] noncomputable def ec27162_7006_1_400 :
    Nat :=
  ec27162_7006_1_294 ec27162_7006_1_18

omit g in
@[reducible] noncomputable def ec27162_7006_1_404 :
    Nat :=
  ec27162_7006_1_256 ec27162_7006_1_43

omit g in
@[reducible] noncomputable def ec27162_7006_1_405 :
    Nat :=
  ec27162_7006_1_274 ec27162_7006_1_28

omit g in
@[reducible] noncomputable def ec27162_7006_1_412 :
    Nat :=
  ec27162_7006_1_289 ec27162_7006_1_15

omit g in
@[reducible] noncomputable def ec27162_7006_1_417 :
    Nat :=
  Nat.add ec27162_7006_1_308 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_422 :
    Nat :=
  ec27162_7006_1_296 ec27162_7006_1_18

omit g in
@[reducible] noncomputable def ec27162_7006_1_443 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_300

omit g in
@[reducible] noncomputable def ec27162_7006_1_444 :
    Nat :=
  Nat.mul (nat_lit 5) ec27162_7006_1_364

omit g in
@[reducible] noncomputable def ec27162_7006_1_452 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_353

omit g in
@[reducible] noncomputable def ec27162_7006_1_454 :
    Nat :=
  Nat.mul (nat_lit 1501824) ec27162_7006_1_343

omit g in
@[reducible] noncomputable def ec27162_7006_1_456 :
    Nat :=
  ec27162_7006_1_262 ec27162_7006_1_43

omit g in
@[reducible] noncomputable def ec27162_7006_1_459 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_7006_1_373

omit g in
@[reducible] noncomputable def ec27162_7006_1_481 :
    Nat :=
  ec27162_7006_1_391 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_490 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_298

omit g in
@[reducible] noncomputable def ec27162_7006_1_496 :
    Nat :=
  ec27162_7006_1_282 ec27162_7006_1_61

omit g in
@[reducible] noncomputable def ec27162_7006_1_500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295)) ec27162_7006_1_329

omit g in
@[reducible] noncomputable def ec27162_7006_1_511 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 28428)) ec27162_7006_1_379

omit g in
@[reducible] noncomputable def ec27162_7006_1_516 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1501818)) ec27162_7006_1_317

omit g in
@[reducible] noncomputable def ec27162_7006_1_521 :
    Nat :=
  ec27162_7006_1_284 ec27162_7006_1_127

omit g in
@[reducible] noncomputable def ec27162_7006_1_522 :
    Nat :=
  ec27162_7006_1_294 ec27162_7006_1_149

omit g in
@[reducible] noncomputable def ec27162_7006_1_524 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_463

omit g in
@[reducible] noncomputable def ec27162_7006_1_525 :
    Nat :=
  Nat.mul (nat_lit 5) ec27162_7006_1_422

omit g in
@[reducible] noncomputable def ec27162_7006_1_528 :
    Nat :=
  ec27162_7006_1_282 ec27162_7006_1_127

omit g in
@[reducible] noncomputable def ec27162_7006_1_530 :
    Nat :=
  ec27162_7006_1_292 ec27162_7006_1_128

omit g in
@[reducible] noncomputable def ec27162_7006_1_539 :
    Nat :=
  ec27162_7006_1_259 ec27162_7006_1_147

omit g in
@[reducible] noncomputable def ec27162_7006_1_554 :
    Nat :=
  ec27162_7006_1_263 ec27162_7006_1_128

omit g in
@[reducible] noncomputable def ec27162_7006_1_561 :
    Nat :=
  ec27162_7006_1_296 ec27162_7006_1_149

omit g in
@[reducible] noncomputable def ec27162_7006_1_566 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_7006_1_496

omit g in
@[reducible] noncomputable def ec27162_7006_1_568 :
    Nat :=
  ec27162_7006_1_262 ec27162_7006_1_109

omit g in
@[reducible] noncomputable def ec27162_7006_1_569 :
    Nat :=
  ec27162_7006_1_276 ec27162_7006_1_116

omit g in
@[reducible] noncomputable def ec27162_7006_1_570 :
    Nat :=
  ec27162_7006_1_280 ec27162_7006_1_147

omit g in
@[reducible] noncomputable def ec27162_7006_1_576 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_479

omit g in
@[reducible] noncomputable def ec27162_7006_1_577 :
    Nat :=
  Nat.mul (nat_lit 52693) ec27162_7006_1_405

omit g in
@[reducible] noncomputable def ec27162_7006_1_584 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_495

omit g in
@[reducible] noncomputable def ec27162_7006_1_591 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_412

omit g in
@[reducible] noncomputable def ec27162_7006_1_602 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_528

omit g in
@[reducible] noncomputable def ec27162_7006_1_614 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_7006_1_570

omit g in
@[reducible] noncomputable def ec27162_7006_1_615 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_539

omit g in
@[reducible] noncomputable def ec27162_7006_1_628 :
    Nat :=
  Nat.mul (nat_lit 12800) ec27162_7006_1_521

omit g in
@[reducible] noncomputable def ec27162_7006_1_630 :
    Nat :=
  Nat.mul (nat_lit 2560) ec27162_7006_1_569

omit g in
@[reducible] noncomputable def ec27162_7006_1_664 :
    Nat :=
  Nat.add ec27162_7006_1_219 ec27162_7006_1_298

omit g in
@[reducible] noncomputable def ec27162_7006_1_668 :
    Nat :=
  Nat.add ec27162_7006_1_187 ec27162_7006_1_378

omit g in
@[reducible] noncomputable def ec27162_7006_1_694 :
    Nat :=
  Nat.add ec27162_7006_1_361 ec27162_7006_1_325

omit g in
@[reducible] noncomputable def ec27162_7006_1_708 :
    Nat :=
  Nat.add ec27162_7006_1_331 ec27162_7006_1_355

omit g in
@[reducible] noncomputable def ec27162_7006_1_732 :
    Nat :=
  Nat.add ec27162_7006_1_338 ec27162_7006_1_404

omit g in
@[reducible] noncomputable def ec27162_7006_1_735 :
    Nat :=
  Nat.add ec27162_7006_1_318 ec27162_7006_1_459

omit g in
@[reducible] noncomputable def ec27162_7006_1_739 :
    Nat :=
  Nat.add ec27162_7006_1_369 ec27162_7006_1_444

omit g in
@[reducible] noncomputable def ec27162_7006_1_744 :
    Nat :=
  Nat.add ec27162_7006_1_404 ec27162_7006_1_374

omit g in
@[reducible] noncomputable def ec27162_7006_1_783 :
    Nat :=
  Nat.add ec27162_7006_1_500 ec27162_7006_1_417

omit g in
@[reducible] noncomputable def ec27162_7006_1_789 :
    Nat :=
  Nat.add ec27162_7006_1_412 ec27162_7006_1_533

omit g in
@[reducible] noncomputable def ec27162_7006_1_790 :
    Nat :=
  ec27162_7006_1_501 ec27162_7006_1_584

omit g in
@[reducible] noncomputable def ec27162_7006_1_791 :
    Nat :=
  Nat.add ec27162_7006_1_454 ec27162_7006_1_525

omit g in
@[reducible] noncomputable def ec27162_7006_1_796 :
    Nat :=
  Nat.add ec27162_7006_1_485 ec27162_7006_1_576

omit g in
@[reducible] noncomputable def ec27162_7006_1_802 :
    Nat :=
  Nat.add ec27162_7006_1_602 ec27162_7006_1_310

omit g in
@[reducible] noncomputable def ec27162_7006_1_806 :
    Nat :=
  Nat.add ec27162_7006_1_400 ec27162_7006_1_561

omit g in
@[reducible] noncomputable def ec27162_7006_1_817 :
    Nat :=
  Nat.add ec27162_7006_1_468 ec27162_7006_1_615

omit g in
@[reducible] noncomputable def ec27162_7006_1_836 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_802

omit g in
@[reducible] noncomputable def ec27162_7006_1_842 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec27162_7006_1_806

omit g in
@[reducible] noncomputable def ec27162_7006_1_843 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_789

omit g in
@[reducible] noncomputable def ec27162_7006_1_854 :
    Nat :=
  Nat.add ec27162_7006_1_614 ec27162_7006_1_524

omit g in
@[reducible] noncomputable def ec27162_7006_1_857 :
    Nat :=
  Nat.add ec27162_7006_1_577 ec27162_7006_1_630

omit g in
@[reducible] noncomputable def ec27162_7006_1_861 :
    Nat :=
  Nat.add ec27162_7006_1_566 ec27162_7006_1_628

omit g in
@[reducible] noncomputable def ec27162_7006_1_870 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec27162_7006_1_817

omit g in
@[reducible] noncomputable def ec27162_7006_1_897 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_854

omit g in
@[reducible] noncomputable def ec27162_7006_1_904 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_861

omit g in
@[reducible] noncomputable def ec27162_7006_1_905 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec27162_7006_1_857

omit g in
@[reducible] noncomputable def ec27162_7006_1_937 :
    Nat :=
  Nat.add ec27162_7006_1_568 ec27162_7006_1_744

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec26791_1900_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_398 (Nat.add ec26791_1900_1_248 ec26791_1900_1_252) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_398 ec26791_1900_1_248 ec26791_1900_1_252 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_398 ec26791_1900_1_79 ec26791_1900_1_45 ec26791_1900_1_160 ec26791_1900_1_198 (ec26791_1900_1_405 ec26791_1900_1_38 ec26791_1900_1_94 (nat_lit 2125) (ec26791_1900_1_383 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_1900_1_441)) (ec26791_1900_1_411 ec26791_1900_1_17 ec26791_1900_1_173 (nat_lit 64) (ec26791_1900_1_396 ec26791_1900_1_31 ec26791_1900_1_17 ec26791_1900_1_314 ec26791_1900_1_393)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 (Nat.add ec26791_1900_1_259 ec26791_1900_1_412) ec26791_1900_1_79 ec26791_1900_1_45 (Nat.mul (nat_lit 2125) ec26791_1900_1_124) (Nat.mul (nat_lit 64) ec26791_1900_1_182) (ec26791_1900_1_331 ec26791_1900_1_38 ec26791_1900_1_124 (nat_lit 2125) (ec26791_1900_1_321 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_1900_1_436)) (ec26791_1900_1_333 ec26791_1900_1_17 ec26791_1900_1_182 (nat_lit 64) (ec26791_1900_1_322 ec26791_1900_1_12 ec26791_1900_1_17 ec26791_1900_1_135 ec26791_1900_1_429)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1900_1_328 ec26791_1900_1_259 ec26791_1900_1_412 Bool.false Bool.false (ec26791_1900_1_327 ec26791_1900_1_241 Bool.false (nat_lit 639) (ec26791_1900_1_326 ec26791_1900_1_38 ec26791_1900_1_15 ec26791_1900_1_122 ec26791_1900_1_205 ec26791_1900_1_443 (ec26791_1900_1_321 ec26791_1900_1_27 ec26791_1900_1_15 ec26791_1900_1_222 ec26791_1900_1_416) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_1900_1_38 ec26791_1900_1_229 ec26791_1900_1_15 ec26791_1900_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_1900_1_15 ec26791_1900_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec26791_1900_1_328 ec26791_1900_1_273 ec26791_1900_1_310 Bool.false Bool.false (ec26791_1900_1_326 ec26791_1900_1_69 ec26791_1900_1_36 ec26791_1900_1_178 ec26791_1900_1_217 (ec26791_1900_1_333 ec26791_1900_1_38 ec26791_1900_1_122 (nat_lit 1485) ec26791_1900_1_443) (ec26791_1900_1_331 ec26791_1900_1_14 ec26791_1900_1_212 (nat_lit 64) (ec26791_1900_1_321 ec26791_1900_1_56 ec26791_1900_1_14 ec26791_1900_1_268 ec26791_1900_1_318)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 (Nat.add ec26791_1900_1_263 ec26791_1900_1_265) ec26791_1900_1_69 ec26791_1900_1_36 (Nat.mul (nat_lit 1485) ec26791_1900_1_96) (Nat.mul (nat_lit 64) ec26791_1900_1_145) (ec26791_1900_1_297 ec26791_1900_1_38 ec26791_1900_1_96 (nat_lit 1485) (ec26791_1900_1_294 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_1900_1_423)) (ec26791_1900_1_299 ec26791_1900_1_14 ec26791_1900_1_145 (nat_lit 64) (ec26791_1900_1_292 ec26791_1900_1_2 ec26791_1900_1_14 ec26791_1900_1_146 ec26791_1900_1_415)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_293 ec26791_1900_1_263 ec26791_1900_1_265 Bool.false Bool.false (ec26791_1900_1_295 ec26791_1900_1_243 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_293 ec26791_1900_1_67 ec26791_1900_1_37 ec26791_1900_1_134 ec26791_1900_1_197 (ec26791_1900_1_299 ec26791_1900_1_38 ec26791_1900_1_106 (nat_lit 297) (ec26791_1900_1_292 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_1900_1_423)) (ec26791_1900_1_297 ec26791_1900_1_18 ec26791_1900_1_168 (nat_lit 128) (ec26791_1900_1_294 ec26791_1900_1_33 ec26791_1900_1_18 ec26791_1900_1_225 ec26791_1900_1_291)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 (Nat.add ec26791_1900_1_232 ec26791_1900_1_257) ec26791_1900_1_67 ec26791_1900_1_37 (Nat.mul (nat_lit 297) ec26791_1900_1_111) (Nat.mul (nat_lit 128) ec26791_1900_1_184) (ec26791_1900_1_357 ec26791_1900_1_38 ec26791_1900_1_111 (nat_lit 297) (ec26791_1900_1_348 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_1900_1_432)) (ec26791_1900_1_366 ec26791_1900_1_18 ec26791_1900_1_184 (nat_lit 128) (ec26791_1900_1_340 ec26791_1900_1_25 ec26791_1900_1_18 ec26791_1900_1_278 ec26791_1900_1_347)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_336 ec26791_1900_1_232 ec26791_1900_1_257 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_336 ec26791_1900_1_228 Bool.false (nat_lit 593) (ec26791_1900_1_356 ec26791_1900_1_38 ec26791_1900_1_229 ec26791_1900_1_108 ec26791_1900_1_148 (ec26791_1900_1_340 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_1900_1_432) (ec26791_1900_1_348 ec26791_1900_1_13 ec26791_1900_1_229 ec26791_1900_1_156 ec26791_1900_1_419) ec26791_1900_1_376)) (ec26791_1900_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_1900_1_229) ec26791_1900_1_35 ec26791_1900_1_186 ec26791_1900_1_202 (ec26791_1900_1_366 ec26791_1900_1_229 ec26791_1900_1_149 (nat_lit 594) (ec26791_1900_1_340 ec26791_1900_1_13 ec26791_1900_1_229 ec26791_1900_1_156 ec26791_1900_1_419)) (ec26791_1900_1_357 ec26791_1900_1_18 ec26791_1900_1_183 (nat_lit 256) (ec26791_1900_1_348 ec26791_1900_1_25 ec26791_1900_1_18 ec26791_1900_1_278 ec26791_1900_1_347)) ec26791_1900_1_165.1))))) (ec26791_1900_1_295 ec26791_1900_1_240 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1900_1_293 ec26791_1900_1_40 ec26791_1900_1_14 ec26791_1900_1_210 ec26791_1900_1_136 (ec26791_1900_1_299 ec26791_1900_1_18 ec26791_1900_1_181 (nat_lit 10) (ec26791_1900_1_292 ec26791_1900_1_33 ec26791_1900_1_18 ec26791_1900_1_225 ec26791_1900_1_291)) (ec26791_1900_1_294 ec26791_1900_1_2 ec26791_1900_1_14 ec26791_1900_1_146 ec26791_1900_1_415) ec26791_1900_1_77))))) (ec26791_1900_1_327 ec26791_1900_1_308 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1900_1_323 ec26791_1900_1_139 ec26791_1900_1_17 ec26791_1900_1_275 ec26791_1900_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec26791_1900_1_323 ec26791_1900_1_43 ec26791_1900_1_14 ec26791_1900_1_213 ec26791_1900_1_211 (ec26791_1900_1_333 ec26791_1900_1_15 ec26791_1900_1_201 (nat_lit 10) (ec26791_1900_1_322 ec26791_1900_1_27 ec26791_1900_1_15 ec26791_1900_1_222 ec26791_1900_1_416)) (ec26791_1900_1_322 ec26791_1900_1_56 ec26791_1900_1_14 ec26791_1900_1_268 ec26791_1900_1_318)) (ec26791_1900_1_321 ec26791_1900_1_12 ec26791_1900_1_17 ec26791_1900_1_135 ec26791_1900_1_429) ec26791_1900_1_164)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_398 ec26791_1900_1_238 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1900_1_398 ec26791_1900_1_17 ec26791_1900_1_282 ec26791_1900_1_194 ec26791_1900_1_143 (ec26791_1900_1_383 ec26791_1900_1_31 ec26791_1900_1_17 ec26791_1900_1_314 ec26791_1900_1_393) (ec26791_1900_1_396 ec26791_1900_1_11 ec26791_1900_1_282 ec26791_1900_1_144 ec26791_1900_1_426) ec26791_1900_1_382))

theorem ec26791_1900_1_449 :
    @LE.le.{0} Real Real.instLE ec26791_1900_1_79 ec26791_1900_1_290 :=
  ec26791_1900_1_104 ec26791_1900_1_381 ec26791_1900_1_334 ec26791_1900_1_79 ec26791_1900_1_290 ec26791_1900_1_142 ec26791_1900_1_179 (ec26791_1900_1_411 ec26791_1900_1_38 ec26791_1900_1_91 (nat_lit 2125) (ec26791_1900_1_396 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_1900_1_441)) (ec26791_1900_1_405 ec26791_1900_1_282 ec26791_1900_1_137 (nat_lit 64) (ec26791_1900_1_383 ec26791_1900_1_11 ec26791_1900_1_282 ec26791_1900_1_144 ec26791_1900_1_426)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_1900_1_446

theorem ec26791_1900_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_389 g) (Nat.add ec26791_1900_1_160 ec26791_1900_1_198) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_408 g ec26791_1900_1_79 ec26791_1900_1_290 ec26791_1900_1_160 ec26791_1900_1_198 (ec26791_1900_1_410 g ec26791_1900_1_38 ec26791_1900_1_94 (nat_lit 2125) (ec26791_1900_1_397 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_1900_1_435 g))) (ec26791_1900_1_403 g ec26791_1900_1_282 ec26791_1900_1_173 (nat_lit 64) (ec26791_1900_1_386 g ec26791_1900_1_31 ec26791_1900_1_282 (ec26791_1900_1_223 g) (ec26791_1900_1_402 g))) ec26791_1900_1_449

theorem ec26791_1900_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_389 g) ec26791_1900_1_252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_389 g) (Nat.add ec26791_1900_1_248 ec26791_1900_1_252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1900_1_389 g) ec26791_1900_1_248 ec26791_1900_1_252 Bool.false Bool.false (ec26791_1900_1_450 g)

theorem ec26791_1900_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_389 g) (Nat.add ec26791_1900_1_248 ec26791_1900_1_252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_451 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1900_1_389 g) ec26791_1900_1_238 Bool.false (nat_lit 63) (ec26791_1900_1_408 g ec26791_1900_1_282 (ec26791_1900_1_16 g) ec26791_1900_1_194 ec26791_1900_1_143 (ec26791_1900_1_397 g ec26791_1900_1_31 ec26791_1900_1_282 (ec26791_1900_1_223 g) (ec26791_1900_1_402 g)) (ec26791_1900_1_386 g ec26791_1900_1_11 (ec26791_1900_1_16 g) ec26791_1900_1_144 (ec26791_1900_1_428 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec26791_1900_1_444)))

theorem ec26791_1900_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_1900_1_79 (ec26791_1900_1_42 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_104 (ec26791_1900_1_379 g) ec26791_1900_1_334 ec26791_1900_1_79 (ec26791_1900_1_42 g) ec26791_1900_1_142 ec26791_1900_1_179 (ec26791_1900_1_403 g ec26791_1900_1_38 ec26791_1900_1_91 (nat_lit 2125) (ec26791_1900_1_386 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_1900_1_435 g))) (ec26791_1900_1_410 g (ec26791_1900_1_16 g) ec26791_1900_1_137 (nat_lit 64) (ec26791_1900_1_397 g ec26791_1900_1_11 (ec26791_1900_1_16 g) ec26791_1900_1_144 (ec26791_1900_1_428 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1900_1_454 g)

theorem ec26791_1900_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) (Nat.add ec26791_1900_1_128 ec26791_1900_1_199) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1900_1_339 g) ec26791_1900_1_79 (ec26791_1900_1_42 g) ec26791_1900_1_128 ec26791_1900_1_199 (ec26791_1900_1_364 g ec26791_1900_1_38 ec26791_1900_1_116 (nat_lit 2125) (ec26791_1900_1_345 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_1900_1_431 g))) (ec26791_1900_1_360 g (ec26791_1900_1_16 g) ec26791_1900_1_188 (nat_lit 64) (ec26791_1900_1_342 g ec26791_1900_1_26 (ec26791_1900_1_16 g) (ec26791_1900_1_281 g) (ec26791_1900_1_352 g))) (ec26791_1900_1_455 g)

theorem ec26791_1900_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) (Nat.mul (Nat.succ (nat_lit 99)) ec26791_1900_1_247) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_362 g ec26791_1900_1_247 Bool.false (nat_lit 99) (ec26791_1900_1_456 g)

theorem ec26791_1900_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) ec26791_1900_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) (Nat.add ec26791_1900_1_262 ec26791_1900_1_266) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1900_1_339 g) ec26791_1900_1_262 ec26791_1900_1_266 Bool.false Bool.false (ec26791_1900_1_457 g)

theorem ec26791_1900_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) (Nat.add ec26791_1900_1_262 ec26791_1900_1_266) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_458 g (ec26791_1900_1_362 g ec26791_1900_1_249 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_1900_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_1900_1_16 g)) (ec26791_1900_1_227 g) ec26791_1900_1_204 ec26791_1900_1_121 (ec26791_1900_1_364 g (ec26791_1900_1_16 g) ec26791_1900_1_169 (nat_lit 100) (ec26791_1900_1_345 g ec26791_1900_1_26 (ec26791_1900_1_16 g) (ec26791_1900_1_281 g) (ec26791_1900_1_352 g))) (ec26791_1900_1_342 g ec26791_1900_1_9 (ec26791_1900_1_227 g) ec26791_1900_1_129 (ec26791_1900_1_420 g)) (ec26791_1900_1_167 g).2.1))

theorem ec26791_1900_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_1900_1_70 (ec26791_1900_1_231 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) (Nat.add ec26791_1900_1_262 ec26791_1900_1_266) ec26791_1900_1_70 (ec26791_1900_1_231 g) (Nat.mul (nat_lit 53125) ec26791_1900_1_102) (Nat.mul (nat_lit 16) ec26791_1900_1_147) (ec26791_1900_1_360 g ec26791_1900_1_38 ec26791_1900_1_102 (nat_lit 53125) (ec26791_1900_1_342 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_1900_1_431 g))) (ec26791_1900_1_364 g (ec26791_1900_1_227 g) ec26791_1900_1_147 (nat_lit 16) (ec26791_1900_1_345 g ec26791_1900_1_9 (ec26791_1900_1_227 g) ec26791_1900_1_129 (ec26791_1900_1_420 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1900_1_459 g)

theorem ec26791_1900_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.add ec26791_1900_1_158 ec26791_1900_1_187) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_358 g ec26791_1900_1_70 (ec26791_1900_1_231 g) ec26791_1900_1_158 ec26791_1900_1_187 (ec26791_1900_1_369 g ec26791_1900_1_38 ec26791_1900_1_100 (nat_lit 53125) (ec26791_1900_1_346 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_1900_1_434 g))) (ec26791_1900_1_367 g (ec26791_1900_1_227 g) ec26791_1900_1_138 (nat_lit 16) (ec26791_1900_1_337 g ec26791_1900_1_5 (ec26791_1900_1_227 g) ec26791_1900_1_133 (ec26791_1900_1_421 g))) (ec26791_1900_1_460 g)

theorem ec26791_1900_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_1900_1_234) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_359 g ec26791_1900_1_234 Bool.false (nat_lit 127) (ec26791_1900_1_461 g)

theorem ec26791_1900_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) (Nat.add ec26791_1900_1_371 ec26791_1900_1_301) (ec26791_1900_1_363 g ec26791_1900_1_371 ec26791_1900_1_301 Bool.true Bool.true (ec26791_1900_1_363 g ec26791_1900_1_264 ec26791_1900_1_253 Bool.true Bool.false (ec26791_1900_1_359 g ec26791_1900_1_250 Bool.true (nat_lit 15) (ec26791_1900_1_368 g (ec26791_1900_1_39 g) ec26791_1900_1_73 ec26791_1900_1_196 ec26791_1900_1_132 (ec26791_1900_1_369 g (ec26791_1900_1_19 g) ec26791_1900_1_172 (nat_lit 128) (ec26791_1900_1_346 g ec26791_1900_1_29 (ec26791_1900_1_19 g) (ec26791_1900_1_279 g) (ec26791_1900_1_353 g))) (ec26791_1900_1_367 g ec26791_1900_1_38 ec26791_1900_1_115 (nat_lit 4255) (ec26791_1900_1_438 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) (Nat.add ec26791_1900_1_239 ec26791_1900_1_254) (ec26791_1900_1_39 g) ec26791_1900_1_73 (Nat.mul (nat_lit 128) ec26791_1900_1_193) ec26791_1900_1_150 (ec26791_1900_1_407 g (ec26791_1900_1_19 g) ec26791_1900_1_193 (nat_lit 128) (ec26791_1900_1_387 g ec26791_1900_1_21 (ec26791_1900_1_19 g) ec26791_1900_1_313 (ec26791_1900_1_399 g))) (ec26791_1900_1_406 g ec26791_1900_1_38 ec26791_1900_1_109 (nat_lit 4255) (ec26791_1900_1_394 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_1900_1_439 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec26791_1900_1_453 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1900_1_395 g) ec26791_1900_1_235 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_1900_1_395 g) (ec26791_1900_1_19 g) ec26791_1900_1_282 ec26791_1900_1_170 ec26791_1900_1_162 (ec26791_1900_1_394 g ec26791_1900_1_21 (ec26791_1900_1_19 g) ec26791_1900_1_313 (ec26791_1900_1_399 g)) (ec26791_1900_1_387 g ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 (ec26791_1900_1_425 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1900_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_1900_1_219 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec26791_1900_1_445 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g))))))))) (ec26791_1900_1_462 g)) (ec26791_1900_1_363 g ec26791_1900_1_195 ec26791_1900_1_255 Bool.true Bool.false (ec26791_1900_1_359 g ec26791_1900_1_140 Bool.true (nat_lit 6731919) (ec26791_1900_1_368 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1900_1_38 (nat_lit 0) ec26791_1900_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_1900_1_354 g)) (ec26791_1900_1_438 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_1900_1_359 g ec26791_1900_1_237 Bool.false (nat_lit 2047) (ec26791_1900_1_358 g (ec26791_1900_1_227 g) (ec26791_1900_1_19 g) ec26791_1900_1_161 ec26791_1900_1_175 (ec26791_1900_1_346 g ec26791_1900_1_5 (ec26791_1900_1_227 g) ec26791_1900_1_133 (ec26791_1900_1_421 g)) (ec26791_1900_1_337 g ec26791_1900_1_29 (ec26791_1900_1_19 g) (ec26791_1900_1_279 g) (ec26791_1900_1_353 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_1900_1_219 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g) (ec26791_1900_1_445 g)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma K_large : 10 ^ 10 ≤ g.K := by exact (@Classical.byContradiction (@LE.le Real Real.instLE ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec26791_1900_1_463 g))

theorem ec26791_1964_1_126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add ec26791_1964_1_69 ec26791_1964_1_68) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_111 g ec26791_1964_1_69 ec26791_1964_1_68 Bool.false Bool.false (ec26791_1964_1_110 g ec26791_1964_1_67 Bool.false (nat_lit 1073741798) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1964_1_101 g) ec26791_1964_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_43 ec26791_1964_1_49 (ec26791_1964_1_104 g ec26791_1964_1_3 ec26791_1964_1_64 ec26791_1964_1_29 (ec26791_1964_1_122 g)) (ec26791_1964_1_121 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g))) (ec26791_1964_1_110 g ec26791_1964_1_65 Bool.false (nat_lit 1073741798) (ec26791_1964_1_106 g ec26791_1964_1_21 ec26791_1964_1_64 ec26791_1964_1_47 ec26791_1964_1_45 (ec26791_1964_1_107 g ec26791_1964_1_17 ec26791_1964_1_40 (nat_lit 10000000000) (ec26791_1964_1_104 g (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42949671972891651996)) (ec26791_1964_1_123 g))) (ec26791_1964_1_102 g ec26791_1964_1_3 ec26791_1964_1_64 ec26791_1964_1_29 (ec26791_1964_1_122 g)) ec26791_1964_1_86))

theorem ec26791_2035_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_2035_1_167 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g))

theorem ec26791_2035_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_394 g) (Nat.add ec26791_2035_1_240 ec26791_2035_1_252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_451 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2035_1_394 g) ec26791_2035_1_239 Bool.false (nat_lit 63) (ec26791_2035_1_409 g ec26791_2035_1_282 (ec26791_2035_1_18 g) ec26791_2035_1_171 ec26791_2035_1_121 (ec26791_2035_1_389 g ec26791_2035_1_31 ec26791_2035_1_282 (ec26791_2035_1_225 g) (ec26791_2035_1_398 g)) (ec26791_2035_1_383 g ec26791_2035_1_11 (ec26791_2035_1_18 g) ec26791_2035_1_122 (ec26791_2035_1_427 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_2035_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g) ec26791_2035_1_444)))

theorem ec26791_2035_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2035_1_64 (ec26791_2035_1_35 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_108 (ec26791_2035_1_381 g) ec26791_2035_1_330 ec26791_2035_1_64 (ec26791_2035_1_35 g) ec26791_2035_1_143 ec26791_2035_1_189 (ec26791_2035_1_408 g ec26791_2035_1_40 ec26791_2035_1_95 (nat_lit 2125) (ec26791_2035_1_383 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_2035_1_435 g))) (ec26791_2035_1_407 g (ec26791_2035_1_18 g) ec26791_2035_1_140 (nat_lit 64) (ec26791_2035_1_389 g ec26791_2035_1_11 (ec26791_2035_1_18 g) ec26791_2035_1_122 (ec26791_2035_1_427 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2035_1_454 g)

theorem ec26791_2035_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) (Nat.add ec26791_2035_1_128 ec26791_2035_1_209) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2035_1_337 g) ec26791_2035_1_64 (ec26791_2035_1_35 g) ec26791_2035_1_128 ec26791_2035_1_209 (ec26791_2035_1_366 g ec26791_2035_1_40 ec26791_2035_1_116 (nat_lit 2125) (ec26791_2035_1_345 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_2035_1_431 g))) (ec26791_2035_1_361 g (ec26791_2035_1_18 g) ec26791_2035_1_185 (nat_lit 64) (ec26791_2035_1_339 g ec26791_2035_1_25 (ec26791_2035_1_18 g) (ec26791_2035_1_279 g) (ec26791_2035_1_344 g))) (ec26791_2035_1_455 g)

theorem ec26791_2035_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) (Nat.mul (Nat.succ (nat_lit 99)) ec26791_2035_1_244) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_364 g ec26791_2035_1_244 Bool.false (nat_lit 99) (ec26791_2035_1_456 g)

theorem ec26791_2035_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) ec26791_2035_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) (Nat.add ec26791_2035_1_259 ec26791_2035_1_260) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2035_1_337 g) ec26791_2035_1_259 ec26791_2035_1_260 Bool.false Bool.false (ec26791_2035_1_457 g)

theorem ec26791_2035_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) (Nat.add ec26791_2035_1_259 ec26791_2035_1_260) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_458 g (ec26791_2035_1_364 g ec26791_2035_1_243 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2035_1_337 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2035_1_18 g)) (ec26791_2035_1_229 g) ec26791_2035_1_196 ec26791_2035_1_127 (ec26791_2035_1_366 g (ec26791_2035_1_18 g) ec26791_2035_1_168 (nat_lit 100) (ec26791_2035_1_345 g ec26791_2035_1_25 (ec26791_2035_1_18 g) (ec26791_2035_1_279 g) (ec26791_2035_1_344 g))) (ec26791_2035_1_339 g ec26791_2035_1_0 (ec26791_2035_1_229 g) ec26791_2035_1_139 (ec26791_2035_1_419 g)) (ec26791_2035_1_167 g).2.1))

theorem ec26791_2035_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2035_1_80 (ec26791_2035_1_231 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) (Nat.add ec26791_2035_1_259 ec26791_2035_1_260) ec26791_2035_1_80 (ec26791_2035_1_231 g) (Nat.mul (nat_lit 53125) ec26791_2035_1_104) (Nat.mul (nat_lit 16) ec26791_2035_1_152) (ec26791_2035_1_361 g ec26791_2035_1_40 ec26791_2035_1_104 (nat_lit 53125) (ec26791_2035_1_339 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec26791_2035_1_431 g))) (ec26791_2035_1_366 g (ec26791_2035_1_229 g) ec26791_2035_1_152 (nat_lit 16) (ec26791_2035_1_345 g ec26791_2035_1_0 (ec26791_2035_1_229 g) ec26791_2035_1_139 (ec26791_2035_1_419 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2035_1_459 g)

theorem ec26791_2035_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.add ec26791_2035_1_123 ec26791_2035_1_177) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_357 g ec26791_2035_1_80 (ec26791_2035_1_231 g) ec26791_2035_1_123 ec26791_2035_1_177 (ec26791_2035_1_367 g ec26791_2035_1_40 ec26791_2035_1_86 (nat_lit 53125) (ec26791_2035_1_343 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_2035_1_432 g))) (ec26791_2035_1_356 g (ec26791_2035_1_229 g) ec26791_2035_1_145 (nat_lit 16) (ec26791_2035_1_351 g ec26791_2035_1_5 (ec26791_2035_1_229 g) ec26791_2035_1_135 (ec26791_2035_1_420 g))) (ec26791_2035_1_460 g)

theorem ec26791_2035_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_2035_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_363 g ec26791_2035_1_237 Bool.false (nat_lit 127) (ec26791_2035_1_461 g)

theorem ec26791_2342_1_100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add ec26791_2342_1_53 ec26791_2342_1_51) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_83 g ec26791_2342_1_53 ec26791_2342_1_51 Bool.false Bool.false (ec26791_2342_1_87 g ec26791_2342_1_50 Bool.false (nat_lit 429496664063) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2342_1_77 g) ec26791_2342_1_48 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2342_1_27 ec26791_2342_1_31 (ec26791_2342_1_79 g ec26791_2342_1_0 ec26791_2342_1_48 ec26791_2342_1_14 (ec26791_2342_1_96 g)) (ec26791_2342_1_78 g ec26791_2342_1_6 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2342_1_55 (ec26791_2342_1_95 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_large g))) (ec26791_2342_1_87 g ec26791_2342_1_49 Bool.false (nat_lit 429496664063) (ec26791_2342_1_85 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_2342_1_10) ec26791_2342_1_48 ec26791_2342_1_29 ec26791_2342_1_28 (ec26791_2342_1_84 g ec26791_2342_1_10 ec26791_2342_1_23 (nat_lit 10000000000) (ec26791_2342_1_79 g (nat_lit 1) ec26791_2342_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17179866567714012659716)) (ec26791_2342_1_97 g))) (ec26791_2342_1_78 g ec26791_2342_1_0 ec26791_2342_1_48 ec26791_2342_1_14 (ec26791_2342_1_96 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2342_1_48 ec26791_2342_1_10 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_2342_1_22 ec26791_2342_1_7 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))

theorem ec26791_2342_1_104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec26791_2342_1_1 g) (ec26791_2342_1_26 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec26791_2342_1_1 g) (ec26791_2342_1_26 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) (Nat.add ec26791_2342_1_75 ec26791_2342_1_89) (ec26791_2342_1_83 g ec26791_2342_1_75 ec26791_2342_1_89 Bool.true Bool.true (ec26791_2342_1_83 g ec26791_2342_1_64 ec26791_2342_1_69 Bool.true Bool.false (ec26791_2342_1_83 g ec26791_2342_1_56 ec26791_2342_1_34 Bool.true Bool.true (ec26791_2342_1_82 g (ec26791_2342_1_26 g) (ec26791_2342_1_1 g) ec26791_2342_1_36 ec26791_2342_1_38 (ec26791_2342_1_79 g ec26791_2342_1_11 (ec26791_2342_1_26 g) (ec26791_2342_1_60 g) (ec26791_2342_1_94 g)) (ec26791_2342_1_93 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec26791_2342_1_1 g) (ec26791_2342_1_26 g) h)) (ec26791_2342_1_87 g ec26791_2342_1_30 Bool.true (nat_lit 4294966633768052326399) (ec26791_2342_1_82 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2342_1_10 (nat_lit 0) ec26791_2342_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2342_1_77 g)) (ec26791_2342_1_98 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec26791_2342_1_100 g)) (ec26791_2342_1_103 g)) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec26791_2686_1_235 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec26791_2686_1_230

@[reducible] noncomputable def ec26791_2686_1_240 :
    Nat :=
  Nat.add ec26791_2686_1_203 ec26791_2686_1_138

@[reducible] noncomputable def ec26791_2686_1_244 :
    Nat :=
  Nat.add ec26791_2686_1_147 ec26791_2686_1_200

@[reducible] noncomputable def ec26791_2686_1_246 :
    Nat :=
  Nat.add ec26791_2686_1_140 ec26791_2686_1_208

@[reducible] noncomputable def ec26791_2686_1_256 :
    Nat :=
  Nat.add ec26791_2686_1_180 ec26791_2686_1_202

@[reducible] noncomputable def ec26791_2686_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec26791_2686_1_246

@[reducible] noncomputable def ec26791_2686_1_260 :
    Nat :=
  ec26791_2686_1_8 ec26791_2686_1_244

@[reducible] noncomputable def ec26791_2686_1_261 :
    Nat :=
  ec26791_2686_1_0 ec26791_2686_1_240

@[reducible] noncomputable def ec26791_2686_1_272 :
    Nat :=
  Nat.add ec26791_2686_1_195 ec26791_2686_1_222

@[reducible] noncomputable def ec26791_2686_1_274 :
    Nat :=
  Nat.add ec26791_2686_1_212 ec26791_2686_1_213

@[reducible] noncomputable def ec26791_2686_1_307 :
    Nat :=
  Nat.add ec26791_2686_1_274 ec26791_2686_1_181

@[reducible] noncomputable def ec26791_2686_1_311 :
    Nat :=
  ec26791_2686_1_10 ec26791_2686_1_307

@[reducible] noncomputable def ec26791_2686_1_412 :
    Nat :=
  Nat.add ec26791_2686_1_272 ec26791_2686_1_311

theorem ec26791_2686_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_398 (Nat.add ec26791_2686_1_243 ec26791_2686_1_253) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_398 ec26791_2686_1_243 ec26791_2686_1_253 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_398 ec26791_2686_1_80 ec26791_2686_1_46 ec26791_2686_1_158 ec26791_2686_1_197 (ec26791_2686_1_409 ec26791_2686_1_42 ec26791_2686_1_99 (nat_lit 2125) (ec26791_2686_1_385 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_2686_1_441)) (ec26791_2686_1_405 ec26791_2686_1_15 ec26791_2686_1_185 (nat_lit 64) (ec26791_2686_1_390 ec26791_2686_1_29 ec26791_2686_1_15 ec26791_2686_1_312 ec26791_2686_1_389)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 (Nat.add ec26791_2686_1_259 ec26791_2686_1_412) ec26791_2686_1_80 ec26791_2686_1_46 (Nat.mul (nat_lit 2125) ec26791_2686_1_124) (Nat.mul (nat_lit 64) ec26791_2686_1_187) (ec26791_2686_1_328 ec26791_2686_1_42 ec26791_2686_1_124 (nat_lit 2125) (ec26791_2686_1_314 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_2686_1_438)) (ec26791_2686_1_329 ec26791_2686_1_15 ec26791_2686_1_187 (nat_lit 64) (ec26791_2686_1_323 ec26791_2686_1_12 ec26791_2686_1_15 ec26791_2686_1_132 ec26791_2686_1_430)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2686_1_333 ec26791_2686_1_259 ec26791_2686_1_412 Bool.false Bool.false (ec26791_2686_1_330 ec26791_2686_1_246 Bool.false (nat_lit 639) (ec26791_2686_1_332 ec26791_2686_1_42 ec26791_2686_1_17 ec26791_2686_1_140 ec26791_2686_1_208 ec26791_2686_1_442 (ec26791_2686_1_314 ec26791_2686_1_34 ec26791_2686_1_17 ec26791_2686_1_224 ec26791_2686_1_416) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_2686_1_42 ec26791_2686_1_229 ec26791_2686_1_17 ec26791_2686_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_2686_1_17 ec26791_2686_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec26791_2686_1_333 ec26791_2686_1_272 ec26791_2686_1_311 Bool.false Bool.false (ec26791_2686_1_332 ec26791_2686_1_71 ec26791_2686_1_41 ec26791_2686_1_195 ec26791_2686_1_222 (ec26791_2686_1_329 ec26791_2686_1_42 ec26791_2686_1_140 (nat_lit 1485) ec26791_2686_1_442) (ec26791_2686_1_328 ec26791_2686_1_14 ec26791_2686_1_217 (nat_lit 64) (ec26791_2686_1_314 ec26791_2686_1_57 ec26791_2686_1_14 ec26791_2686_1_269 ec26791_2686_1_321)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 (Nat.add ec26791_2686_1_260 ec26791_2686_1_261) ec26791_2686_1_71 ec26791_2686_1_41 (Nat.mul (nat_lit 1485) ec26791_2686_1_101) (Nat.mul (nat_lit 64) ec26791_2686_1_151) (ec26791_2686_1_297 ec26791_2686_1_42 ec26791_2686_1_101 (nat_lit 1485) (ec26791_2686_1_286 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_2686_1_422)) (ec26791_2686_1_299 ec26791_2686_1_14 ec26791_2686_1_151 (nat_lit 64) (ec26791_2686_1_289 ec26791_2686_1_2 ec26791_2686_1_14 ec26791_2686_1_130 ec26791_2686_1_414)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_292 ec26791_2686_1_260 ec26791_2686_1_261 Bool.false Bool.false (ec26791_2686_1_295 ec26791_2686_1_244 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_292 ec26791_2686_1_65 ec26791_2686_1_37 ec26791_2686_1_147 ec26791_2686_1_200 (ec26791_2686_1_299 ec26791_2686_1_42 ec26791_2686_1_107 (nat_lit 297) (ec26791_2686_1_289 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_2686_1_422)) (ec26791_2686_1_297 ec26791_2686_1_19 ec26791_2686_1_188 (nat_lit 128) (ec26791_2686_1_286 ec26791_2686_1_21 ec26791_2686_1_19 ec26791_2686_1_223 ec26791_2686_1_287)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 (Nat.add ec26791_2686_1_235 ec26791_2686_1_256) ec26791_2686_1_65 ec26791_2686_1_37 (Nat.mul (nat_lit 297) ec26791_2686_1_113) (Nat.mul (nat_lit 128) ec26791_2686_1_183) (ec26791_2686_1_360 ec26791_2686_1_42 ec26791_2686_1_113 (nat_lit 297) (ec26791_2686_1_352 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_2686_1_431)) (ec26791_2686_1_369 ec26791_2686_1_19 ec26791_2686_1_183 (nat_lit 128) (ec26791_2686_1_348 ec26791_2686_1_26 ec26791_2686_1_19 ec26791_2686_1_279 ec26791_2686_1_351)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_354 ec26791_2686_1_235 ec26791_2686_1_256 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_354 ec26791_2686_1_230 Bool.false (nat_lit 593) (ec26791_2686_1_361 ec26791_2686_1_42 ec26791_2686_1_229 ec26791_2686_1_111 ec26791_2686_1_154 (ec26791_2686_1_348 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_2686_1_431) (ec26791_2686_1_352 ec26791_2686_1_13 ec26791_2686_1_229 ec26791_2686_1_160 ec26791_2686_1_418) ec26791_2686_1_377)) (ec26791_2686_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_2686_1_229) ec26791_2686_1_36 ec26791_2686_1_180 ec26791_2686_1_202 (ec26791_2686_1_369 ec26791_2686_1_229 ec26791_2686_1_152 (nat_lit 594) (ec26791_2686_1_348 ec26791_2686_1_13 ec26791_2686_1_229 ec26791_2686_1_160 ec26791_2686_1_418)) (ec26791_2686_1_360 ec26791_2686_1_19 ec26791_2686_1_174 (nat_lit 256) (ec26791_2686_1_352 ec26791_2686_1_26 ec26791_2686_1_19 ec26791_2686_1_279 ec26791_2686_1_351)) ec26791_2686_1_165.1))))) (ec26791_2686_1_295 ec26791_2686_1_240 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2686_1_292 ec26791_2686_1_38 ec26791_2686_1_14 ec26791_2686_1_203 ec26791_2686_1_138 (ec26791_2686_1_299 ec26791_2686_1_19 ec26791_2686_1_192 (nat_lit 10) (ec26791_2686_1_289 ec26791_2686_1_21 ec26791_2686_1_19 ec26791_2686_1_223 ec26791_2686_1_287)) (ec26791_2686_1_286 ec26791_2686_1_2 ec26791_2686_1_14 ec26791_2686_1_130 ec26791_2686_1_414) ec26791_2686_1_78))))) (ec26791_2686_1_330 ec26791_2686_1_307 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2686_1_318 ec26791_2686_1_127 ec26791_2686_1_15 ec26791_2686_1_274 ec26791_2686_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec26791_2686_1_318 ec26791_2686_1_43 ec26791_2686_1_14 ec26791_2686_1_212 ec26791_2686_1_213 (ec26791_2686_1_329 ec26791_2686_1_17 ec26791_2686_1_211 (nat_lit 10) (ec26791_2686_1_323 ec26791_2686_1_34 ec26791_2686_1_17 ec26791_2686_1_224 ec26791_2686_1_416)) (ec26791_2686_1_323 ec26791_2686_1_57 ec26791_2686_1_14 ec26791_2686_1_269 ec26791_2686_1_321)) (ec26791_2686_1_314 ec26791_2686_1_12 ec26791_2686_1_15 ec26791_2686_1_132 ec26791_2686_1_430) ec26791_2686_1_167)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_398 ec26791_2686_1_237 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2686_1_398 ec26791_2686_1_15 ec26791_2686_1_281 ec26791_2686_1_177 ec26791_2686_1_146 (ec26791_2686_1_385 ec26791_2686_1_29 ec26791_2686_1_15 ec26791_2686_1_312 ec26791_2686_1_389) (ec26791_2686_1_390 ec26791_2686_1_11 ec26791_2686_1_281 ec26791_2686_1_148 ec26791_2686_1_427) ec26791_2686_1_382))

theorem ec26791_2686_1_448 :
    @LE.le.{0} Real Real.instLE ec26791_2686_1_80 ec26791_2686_1_288 :=
  ec26791_2686_1_109 ec26791_2686_1_378 ec26791_2686_1_334 ec26791_2686_1_80 ec26791_2686_1_288 ec26791_2686_1_144 ec26791_2686_1_190 (ec26791_2686_1_405 ec26791_2686_1_42 ec26791_2686_1_96 (nat_lit 2125) (ec26791_2686_1_390 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_2686_1_441)) (ec26791_2686_1_409 ec26791_2686_1_281 ec26791_2686_1_139 (nat_lit 64) (ec26791_2686_1_385 ec26791_2686_1_11 ec26791_2686_1_281 ec26791_2686_1_148 ec26791_2686_1_427)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_2686_1_446

theorem ec26791_2686_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_393 g) (Nat.add ec26791_2686_1_158 ec26791_2686_1_197) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_406 g ec26791_2686_1_80 ec26791_2686_1_288 ec26791_2686_1_158 ec26791_2686_1_197 (ec26791_2686_1_408 g ec26791_2686_1_42 ec26791_2686_1_99 (nat_lit 2125) (ec26791_2686_1_392 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_2686_1_436 g))) (ec26791_2686_1_403 g ec26791_2686_1_281 ec26791_2686_1_185 (nat_lit 64) (ec26791_2686_1_400 g ec26791_2686_1_29 ec26791_2686_1_281 (ec26791_2686_1_227 g) (ec26791_2686_1_402 g))) ec26791_2686_1_448

theorem ec26791_2686_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_393 g) ec26791_2686_1_253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_393 g) (Nat.add ec26791_2686_1_243 ec26791_2686_1_253) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2686_1_393 g) ec26791_2686_1_243 ec26791_2686_1_253 Bool.false Bool.false (ec26791_2686_1_450 g)

theorem ec26791_2786_1_22 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_2786_1_6 g).2

theorem ec26791_2786_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_31 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_217 (ec26791_2786_1_31 g) (ec26791_2786_1_493 g) (ec26791_2786_1_538 g)

theorem ec26791_2786_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_2786_1_31 g)) (Nat.mul (nat_lit 4) ec26791_2786_1_337) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g (ec26791_2786_1_31 g) ec26791_2786_1_337 (nat_lit 4) (ec26791_2786_1_542 g)

theorem ec26791_2786_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_197 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_211) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_211 (ec26791_2786_1_197 g) (ec26791_2786_1_492 g) (ec26791_2786_1_540 g)

theorem ec26791_2786_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_197 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_211) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_211 (ec26791_2786_1_197 g) (ec26791_2786_1_492 g) (ec26791_2786_1_540 g)

theorem ec26791_2786_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec26791_2786_1_197 g)) (Nat.mul (nat_lit 2) ec26791_2786_1_333) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g (ec26791_2786_1_197 g) ec26791_2786_1_333 (nat_lit 2) (ec26791_2786_1_552 g)

theorem ec26791_2786_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_194 g) ec26791_2786_1_345 → @Eq.{1} Real (ec26791_2786_1_197 g) (ec26791_2786_1_194 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_334 ec26791_2786_1_345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_197 g) (ec26791_2786_1_194 g) ec26791_2786_1_334 ec26791_2786_1_345 (ec26791_2786_1_553 g)

theorem ec26791_2786_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_250 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_202) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_202 (ec26791_2786_1_250 g) (ec26791_2786_1_491 g) (ec26791_2786_1_551 g)

theorem ec26791_2786_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_202) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_202 (ec26791_2786_1_250 g) (ec26791_2786_1_491 g) (ec26791_2786_1_551 g)

theorem ec26791_2786_1_563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_194 g) (ec26791_2786_1_184 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_341 ec26791_2786_1_347) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_194 g) (ec26791_2786_1_184 g) ec26791_2786_1_341 ec26791_2786_1_347 (ec26791_2786_1_506 g ec26791_2786_1_219 (ec26791_2786_1_194 g) (ec26791_2786_1_495 g) (ec26791_2786_1_537 g)) (ec26791_2786_1_507 g ec26791_2786_1_223 (ec26791_2786_1_184 g) (ec26791_2786_1_497 g) (ec26791_2786_1_529 g))

theorem ec26791_2786_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_341 ec26791_2786_1_347) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_563 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec26791_2786_1_73 (ec26791_2786_1_99 g)).2.2.1

theorem ec26791_2786_1_565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec26791_2786_1_197 g)) ec26791_2786_1_339 → @Eq.{1} Real (ec26791_2786_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec26791_2786_1_197 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_329 ec26791_2786_1_339) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec26791_2786_1_197 g)) ec26791_2786_1_329 ec26791_2786_1_339 (ec26791_2786_1_558 g)

theorem ec26791_2786_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_150 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_191 (ec26791_2786_1_150 g) (ec26791_2786_1_489 g) (ec26791_2786_1_560 g)

theorem ec26791_2786_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_191 (ec26791_2786_1_150 g) (ec26791_2786_1_489 g) (ec26791_2786_1_560 g)

theorem ec26791_2786_1_569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 1342177279)) ec26791_2786_1_413) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_413 Bool.false (nat_lit 1342177279) (ec26791_2786_1_564 g)

theorem ec26791_2786_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec26791_2786_1_150 g)) (Nat.mul (nat_lit 200) ec26791_2786_1_327) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g (ec26791_2786_1_150 g) ec26791_2786_1_327 (nat_lit 200) (ec26791_2786_1_567 g)

theorem ec26791_2786_1_575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_2786_1_31 g)) ec26791_2786_1_343 → @Eq.{1} Real (ec26791_2786_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_2786_1_31 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_328 ec26791_2786_1_343) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_2786_1_31 g)) ec26791_2786_1_328 ec26791_2786_1_343 (ec26791_2786_1_566 g)

theorem ec26791_2786_1_576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_326 ec26791_2786_1_351) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_546 g (ec26791_2786_1_461 g ec26791_2786_1_342 Bool.false (nat_lit 1279871) (ec26791_2786_1_464 g ec26791_2786_1_214 (ec26791_2786_1_29 g) ec26791_2786_1_240 ec26791_2786_1_221 (ec26791_2786_1_457 g ec26791_2786_1_151 ec26791_2786_1_214 (ec26791_2786_1_432 g) (ec26791_2786_1_496 g)) (ec26791_2786_1_527 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_2786_1_205 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec26791_2786_1_519)))

theorem ec26791_2786_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_213 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_187) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_187 (ec26791_2786_1_213 g) (ec26791_2786_1_486 g) (ec26791_2786_1_568 g)

theorem ec26791_2786_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) ec26791_2786_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_408 ec26791_2786_1_415) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_408 ec26791_2786_1_415 Bool.false Bool.false (ec26791_2786_1_576 g)

theorem ec26791_2786_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec26791_2786_1_150 g)) ec26791_2786_1_330 → @Eq.{1} Real (ec26791_2786_1_213 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec26791_2786_1_150 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_325 ec26791_2786_1_330) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_213 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec26791_2786_1_150 g)) ec26791_2786_1_325 ec26791_2786_1_330 (ec26791_2786_1_580 g)

theorem ec26791_2786_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_249 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_177 (ec26791_2786_1_249 g) (ec26791_2786_1_482 g) (ec26791_2786_1_579 g)

theorem ec26791_2786_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_250 g) ec26791_2786_1_331 → @Eq.{1} Real (ec26791_2786_1_249 g) (ec26791_2786_1_250 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_309 ec26791_2786_1_331) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_249 g) (ec26791_2786_1_250 g) ec26791_2786_1_309 ec26791_2786_1_331 (ec26791_2786_1_585 g)

theorem ec26791_2786_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_197 g) (ec26791_2786_1_194 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_334 ec26791_2786_1_345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_557 g (ec26791_2786_1_507 g ec26791_2786_1_219 (ec26791_2786_1_194 g) (ec26791_2786_1_495 g) (ec26791_2786_1_537 g))

theorem ec26791_2786_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_334 ec26791_2786_1_345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_592 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec26791_2786_1_180 g) (ec26791_2786_1_183 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec26791_2786_1_50 (ec26791_2786_1_99 g)))

theorem ec26791_2786_1_595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 1342177279)) ec26791_2786_1_411) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_411 Bool.false (nat_lit 1342177279) (ec26791_2786_1_593 g)

theorem ec26791_2786_1_596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_48 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_164) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_164 (ec26791_2786_1_48 g) (ec26791_2786_1_472 g) (ec26791_2786_1_591 g)

theorem ec26791_2786_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_412 ec26791_2786_1_414) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_412 ec26791_2786_1_414 Bool.false Bool.false (ec26791_2786_1_595 g)

theorem ec26791_2786_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_3 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_139 (ec26791_2786_1_3 g) (ec26791_2786_1_450 g) (ec26791_2786_1_609 g)

theorem ec26791_2786_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_2786_1_31 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_328 ec26791_2786_1_343) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_575 g (ec26791_2786_1_549 g)

theorem ec26791_2786_1_618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_328 ec26791_2786_1_343) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_617 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_40 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec26791_2786_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_57 g) ec26791_2786_1_283 → @Eq.{1} Real (ec26791_2786_1_57 g) (ec26791_2786_1_3 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_288 ec26791_2786_1_283) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_513 g (ec26791_2786_1_3 g) (ec26791_2786_1_57 g) ec26791_2786_1_288 ec26791_2786_1_283 (ec26791_2786_1_614 g)

theorem ec26791_2786_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec26791_2786_1_197 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_329 ec26791_2786_1_339) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_565 g (ec26791_2786_1_556 g)

theorem ec26791_2786_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_57 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_133 (ec26791_2786_1_57 g) (ec26791_2786_1_446 g) (ec26791_2786_1_616 g)

theorem ec26791_2786_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_329 ec26791_2786_1_339) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_621 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec26791_2786_1_180 g) ec26791_2786_1_50 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec26791_2786_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 134217727999)) ec26791_2786_1_405) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_405 Bool.false (nat_lit 134217727999) (ec26791_2786_1_618 g)

theorem ec26791_2786_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_406) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_406 Bool.false (nat_lit 671088639) (ec26791_2786_1_625 g)

theorem ec26791_2786_1_634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_410 ec26791_2786_1_471) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_410 ec26791_2786_1_471 Bool.false Bool.false (ec26791_2786_1_626 g)

theorem ec26791_2786_1_641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_431 g) (ec26791_2786_1_637 g)

theorem ec26791_2786_1_643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_431 g) (ec26791_2786_1_637 g)

theorem ec26791_2786_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_48 g) ec26791_2786_1_300 → @Eq.{1} Real (ec26791_2786_1_48 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_275 ec26791_2786_1_300) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_513 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_48 g) ec26791_2786_1_275 ec26791_2786_1_300 (ec26791_2786_1_643 g)

theorem ec26791_2786_1_647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_89) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec26791_2786_1_427 g) (ec26791_2786_1_642 g)

theorem ec26791_2786_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_249 g) (ec26791_2786_1_250 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_309 ec26791_2786_1_331) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_588 g (ec26791_2786_1_559 g)

theorem ec26791_2786_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_309 ec26791_2786_1_331) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_648 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec26791_2786_1_244 g) (ec26791_2786_1_242 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec26791_2786_1_173 g) ec26791_2786_1_50))

theorem ec26791_2786_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_272 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_270 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_516 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_270 ec26791_2786_1_272 (ec26791_2786_1_647 g)

theorem ec26791_2786_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_213 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec26791_2786_1_150 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_325 ec26791_2786_1_330) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_582 g (ec26791_2786_1_574 g)

theorem ec26791_2786_1_656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_325 ec26791_2786_1_330) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_655 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec26791_2786_1_146 g) ec26791_2786_1_39 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec26791_2786_1_657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_399) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_399 Bool.false (nat_lit 671088639) (ec26791_2786_1_649 g)

theorem ec26791_2786_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_44 ec26791_2786_1_149 (ec26791_2786_1_169 g) (ec26791_2786_1_652 g)

theorem ec26791_2786_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_400) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_400 Bool.false (nat_lit 671088639) (ec26791_2786_1_656 g)

theorem ec26791_2786_1_664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_467 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_401 ec26791_2786_1_467) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_401 ec26791_2786_1_467 Bool.false Bool.false (ec26791_2786_1_657 g)

theorem ec26791_2786_1_668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec26791_2786_1_149)) (Nat.mul (nat_lit 100) ec26791_2786_1_257) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_512 g ec26791_2786_1_149 ec26791_2786_1_257 (nat_lit 100) (ec26791_2786_1_659 g)

theorem ec26791_2786_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_402 ec26791_2786_1_409) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_402 ec26791_2786_1_409 Bool.false Bool.false (ec26791_2786_1_662 g)

theorem ec26791_2786_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_102 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g (nat_lit 1) (ec26791_2786_1_102 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49516534537951014151872315392)) (ec26791_2786_1_666 g)

theorem ec26791_2786_1_676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec26791_2786_1_55) (Nat.mul (nat_lit 70) ec26791_2786_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_517 g (nat_lit 70) (ec26791_2786_1_667 g)

theorem ec26791_2786_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_74 ec26791_2786_1_260 → @LT.lt.{0} Real Real.instLT ec26791_2786_1_157 ec26791_2786_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_265 ec26791_2786_1_260) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g ec26791_2786_1_157 ec26791_2786_1_74 ec26791_2786_1_265 ec26791_2786_1_260 (ec26791_2786_1_668 g)

theorem ec26791_2786_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add (nat_lit 0) ec26791_2786_1_251) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_55 (nat_lit 0) ec26791_2786_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2786_1_503 g)) (ec26791_2786_1_667 g)

theorem ec26791_2786_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add (nat_lit 0) ec26791_2786_1_251) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_679 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec26791_2786_1_682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_272 → @Eq.{1} Real (ec26791_2786_1_102 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_247 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_102 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_247 ec26791_2786_1_272 (ec26791_2786_1_674 g)

theorem ec26791_2786_1_683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_412 ec26791_2786_1_414) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_602 g (ec26791_2786_1_569 g)

theorem ec26791_2786_1_685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 12379133634487744221319790591)) ec26791_2786_1_261) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_261 Bool.true (nat_lit 12379133634487744221319790591) (ec26791_2786_1_680 g)

theorem ec26791_2786_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_370 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_269 ec26791_2786_1_370) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_269 ec26791_2786_1_370 Bool.true Bool.true (ec26791_2786_1_685 g)

theorem ec26791_2786_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_48 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_275 ec26791_2786_1_300) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_644 g (ec26791_2786_1_596 g)

theorem ec26791_2786_1_693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_275 ec26791_2786_1_300) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_692 g (ec26791_2786_1_22 g)

theorem ec26791_2786_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_57 g) (ec26791_2786_1_3 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_288 ec26791_2786_1_283) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_620 g (ec26791_2786_1_624 g)

theorem ec26791_2786_1_695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_288 ec26791_2786_1_283) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_694 g (ec26791_2786_1_33 g).2

theorem ec26791_2786_1_696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 947716095)) ec26791_2786_1_384) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_384 Bool.false (nat_lit 947716095) (ec26791_2786_1_693 g)

theorem ec26791_2786_1_698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_385) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_385 Bool.false (nat_lit 671088639) (ec26791_2786_1_695 g)

theorem ec26791_2786_1_699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_389 ec26791_2786_1_390) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_389 ec26791_2786_1_390 Bool.false Bool.false (ec26791_2786_1_698 g)

theorem ec26791_2786_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_270 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_650 g (ec26791_2786_1_641 g)

theorem ec26791_2786_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_402 ec26791_2786_1_409) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_672 g (ec26791_2786_1_627 g)

theorem ec26791_2786_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_410 ec26791_2786_1_471) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_634 g (ec26791_2786_1_683 g)

theorem ec26791_2786_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_102 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_247 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_682 g (ec26791_2786_1_641 g)

theorem ec26791_2786_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec26791_2786_1_157 ec26791_2786_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_265 ec26791_2786_1_260) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_678 g (ec26791_2786_1_676 g)

theorem ec26791_2786_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_265 ec26791_2786_1_260) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_718 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec26791_2786_1_720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 111542271)) ec26791_2786_1_366) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_366 Bool.true (nat_lit 111542271) (ec26791_2786_1_719 g)

theorem ec26791_2786_1_738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_401 ec26791_2786_1_467) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_664 g (ec26791_2786_1_711 g)

theorem ec26791_2786_1_739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_479 ec26791_2786_1_484) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_479 ec26791_2786_1_484 Bool.false Bool.false (ec26791_2786_1_738 g)

theorem ec26791_2786_1_740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_389 ec26791_2786_1_390) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_699 g (ec26791_2786_1_696 g)

theorem ec26791_2786_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_269 ec26791_2786_1_370) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_686 g (ec26791_2786_1_720 g)

theorem ec26791_2786_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_479 ec26791_2786_1_484) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_739 g (ec26791_2786_1_714 g)

theorem ec26791_2786_1_786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec26791_2786_1_386 g) (ec26791_2786_1_26 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_349 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec26791_2786_1_386 g) (ec26791_2786_1_26 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) (Nat.add ec26791_2786_1_85 ec26791_2786_1_141) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_349 g) (nat_lit 0) (ec26791_2786_1_61 ec26791_2786_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec26791_2786_1_439 g)) (ec26791_2786_1_440 g ec26791_2786_1_20 (ec26791_2786_1_349 g) (ec26791_2786_1_392 g) (ec26791_2786_1_441 g)) (nat_lit 99999) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2786_1_439 g) ec26791_2786_1_85 ec26791_2786_1_141 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2786_1_439 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_386 g) (nat_lit 0) ec26791_2786_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2786_1_439 g)) (ec26791_2786_1_438 g (nat_lit 1) (ec26791_2786_1_386 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) (ec26791_2786_1_490 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_26 g) (ec26791_2786_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_26 g) (ec26791_2786_1_37 g)) (ec26791_2786_1_785 g h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec26791_2786_1_439 g) (ec26791_2786_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (ec26791_2786_1_349 g)) ec26791_2786_1_64 ec26791_2786_1_97 (ec26791_2786_1_440 g (nat_lit 1) (ec26791_2786_1_386 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) (ec26791_2786_1_490 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2786_1_439 g) (ec26791_2786_1_349 g) ec26791_2786_1_91 (nat_lit 100000) (ec26791_2786_1_438 g ec26791_2786_1_20 (ec26791_2786_1_349 g) (ec26791_2786_1_392 g) (ec26791_2786_1_441 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec26791_2786_1_386 g) (ec26791_2786_1_349 g) Bool.false (nat_lit 100000) (nat_lit 0) (ec26791_2786_1_398 g))))

theorem ec26791_3356_1_164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_3356_1_10) ec26791_3356_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec26791_3356_1_10)) (Nat.mul n ec26791_3356_1_98) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_160 g ec26791_3356_1_10 ec26791_3356_1_98

theorem ec26791_3356_1_167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_3356_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_52 ec26791_3356_1_51) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_156 g ec26791_3356_1_51 ec26791_3356_1_10 (ec26791_3356_1_149 g) (ec26791_3356_1_152 g)

theorem ec26791_3356_1_175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_41 ec26791_3356_1_133 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_41 (ec26791_3356_1_82 g) ec26791_3356_1_133 (ec26791_3356_1_174 g)

theorem ec26791_3356_1_177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_37 ec26791_3356_1_129 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_37 ec26791_3356_1_8 ec26791_3356_1_129 (ec26791_3356_1_175 g)

theorem ec26791_3356_1_178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_31 ec26791_3356_1_125 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_31 ec26791_3356_1_6 ec26791_3356_1_125 (ec26791_3356_1_177 g)

theorem ec26791_3356_1_179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_26 ec26791_3356_1_118 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_26 ec26791_3356_1_5 ec26791_3356_1_118 (ec26791_3356_1_178 g)

theorem ec26791_3356_1_180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_13 ec26791_3356_1_102 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_13 ec26791_3356_1_50 ec26791_3356_1_102 (ec26791_3356_1_179 g)

theorem ec26791_3356_1_181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_3356_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_52 ec26791_3356_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_156 g ec26791_3356_1_13 ec26791_3356_1_50 ec26791_3356_1_102 (ec26791_3356_1_179 g)

theorem ec26791_3356_1_182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_0 ec26791_3356_1_38 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_0 ec26791_3356_1_78 ec26791_3356_1_38 (ec26791_3356_1_180 g)

theorem ec26791_3356_1_183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_124 ec26791_3356_1_86) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_3356_1_9 g) ec26791_3356_1_11) (ec26791_3356_1_63 g) ec26791_3356_1_124 ec26791_3356_1_86 (ec26791_3356_1_161 g (ec26791_3356_1_9 g) ec26791_3356_1_11 ec26791_3356_1_89 ec26791_3356_1_94 (ec26791_3356_1_156 g ec26791_3356_1_48 (ec26791_3356_1_9 g) (ec26791_3356_1_144 g) (ec26791_3356_1_171 g)) (ec26791_3356_1_156 g ec26791_3356_1_49 ec26791_3356_1_11 (ec26791_3356_1_147 g) (ec26791_3356_1_168 g))) (ec26791_3356_1_154 g ec26791_3356_1_42 (ec26791_3356_1_63 g) (ec26791_3356_1_141 g) (ec26791_3356_1_173 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec26791_3356_1_57 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec26791_3356_1_170 g))

theorem ec26791_3356_1_184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_3356_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_3356_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_80 ec26791_3356_1_71) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_3356_1_8) ec26791_3356_1_6 ec26791_3356_1_80 ec26791_3356_1_71 (ec26791_3356_1_160 g ec26791_3356_1_8 ec26791_3356_1_76 (nat_lit 10) (ec26791_3356_1_156 g ec26791_3356_1_37 ec26791_3356_1_8 ec26791_3356_1_129 (ec26791_3356_1_175 g))) (ec26791_3356_1_154 g ec26791_3356_1_31 ec26791_3356_1_6 ec26791_3356_1_125 (ec26791_3356_1_177 g))

theorem ec26791_3356_1_185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_80 ec26791_3356_1_71) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_184 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec26791_3356_1_186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_3356_1_136) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_136 Bool.false (nat_lit 127) (ec26791_3356_1_183 g)

theorem ec26791_3356_1_187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_62 ec26791_3356_1_90) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_163 g ec26791_3356_1_78 (ec26791_3356_1_9 g) ec26791_3356_1_62 ec26791_3356_1_90 (ec26791_3356_1_156 g ec26791_3356_1_0 ec26791_3356_1_78 ec26791_3356_1_38 (ec26791_3356_1_180 g)) (ec26791_3356_1_154 g ec26791_3356_1_48 (ec26791_3356_1_9 g) (ec26791_3356_1_144 g) (ec26791_3356_1_171 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_3356_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec26791_3356_1_169)

theorem ec26791_3356_1_188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_3356_1_113) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_113 Bool.false (nat_lit 127) (ec26791_3356_1_185 g)

theorem ec26791_3356_1_189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_3356_1_112) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_112 Bool.false (nat_lit 127) (ec26791_3356_1_187 g)

theorem ec26791_3356_1_190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) ec26791_3356_1_114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_116 ec26791_3356_1_114) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_116 ec26791_3356_1_114 Bool.false Bool.false (ec26791_3356_1_188 g)

theorem ec26791_3356_1_191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) ec26791_3356_1_134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_137 ec26791_3356_1_134) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_137 ec26791_3356_1_134 Bool.false Bool.false (ec26791_3356_1_186 g)

theorem ec26791_3356_1_192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_3356_1_82 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_3356_1_63 g) (ec26791_3356_1_7 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_121 ec26791_3356_1_79) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_3356_1_63 g) (ec26791_3356_1_7 g)) (ec26791_3356_1_82 g) ec26791_3356_1_121 ec26791_3356_1_79 (ec26791_3356_1_161 g (ec26791_3356_1_63 g) (ec26791_3356_1_7 g) ec26791_3356_1_85 ec26791_3356_1_87 (ec26791_3356_1_156 g ec26791_3356_1_42 (ec26791_3356_1_63 g) (ec26791_3356_1_141 g) (ec26791_3356_1_173 g)) (ec26791_3356_1_156 g ec26791_3356_1_43 (ec26791_3356_1_7 g) (ec26791_3356_1_143 g) (ec26791_3356_1_172 g))) (ec26791_3356_1_154 g ec26791_3356_1_41 (ec26791_3356_1_82 g) ec26791_3356_1_133 (ec26791_3356_1_174 g))

theorem ec26791_3356_1_193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_3356_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_3356_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_68 ec26791_3356_1_83) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_163 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_3356_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_3356_1_8) ec26791_3356_1_68 ec26791_3356_1_83 (ec26791_3356_1_160 g ec26791_3356_1_50 ec26791_3356_1_64 (nat_lit 594) (ec26791_3356_1_181 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_3356_1_155 g) ec26791_3356_1_8 ec26791_3356_1_75 (nat_lit 256) (ec26791_3356_1_154 g ec26791_3356_1_37 ec26791_3356_1_8 ec26791_3356_1_129 (ec26791_3356_1_175 g)))

theorem ec26791_3356_1_194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_68 ec26791_3356_1_83) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_193 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec26791_3356_1_195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) ec26791_3356_1_146 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_115 ec26791_3356_1_146) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_115 ec26791_3356_1_146 Bool.false Bool.false (ec26791_3356_1_189 g)

theorem ec26791_3356_1_196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 4)) ec26791_3356_1_111) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_111 Bool.false (nat_lit 4) (ec26791_3356_1_194 g)

theorem ec26791_3356_1_197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_3356_1_78 ec26791_3356_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_70 ec26791_3356_1_61) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g ec26791_3356_1_5 ec26791_3356_1_78 ec26791_3356_1_70 ec26791_3356_1_61 (ec26791_3356_1_156 g ec26791_3356_1_26 ec26791_3356_1_5 ec26791_3356_1_118 (ec26791_3356_1_178 g)) (ec26791_3356_1_154 g ec26791_3356_1_0 ec26791_3356_1_78 ec26791_3356_1_38 (ec26791_3356_1_180 g))

theorem ec26791_3356_1_198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_70 ec26791_3356_1_61) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_197 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_3356_1_73 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_3356_1_59)

theorem ec26791_3356_1_199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_3356_1_109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_109 Bool.false (nat_lit 127) (ec26791_3356_1_198 g)

theorem ec26791_3356_1_200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_3356_1_5 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_3356_1_20 ec26791_3356_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_123 ec26791_3356_1_69) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_3356_1_20 ec26791_3356_1_6) ec26791_3356_1_5 ec26791_3356_1_123 ec26791_3356_1_69 (ec26791_3356_1_161 g ec26791_3356_1_20 ec26791_3356_1_6 ec26791_3356_1_100 ec26791_3356_1_72 (ec26791_3356_1_164 g (nat_lit 10) (ec26791_3356_1_167 g)) (ec26791_3356_1_156 g ec26791_3356_1_31 ec26791_3356_1_6 ec26791_3356_1_125 (ec26791_3356_1_177 g))) (ec26791_3356_1_154 g ec26791_3356_1_26 ec26791_3356_1_5 ec26791_3356_1_118 (ec26791_3356_1_178 g))

theorem ec26791_3356_1_201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_123 ec26791_3356_1_69) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_200 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec26791_3356_1_202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_3356_1_50 ec26791_3356_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_55 ec26791_3356_1_65) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_158 g ec26791_3356_1_16 ec26791_3356_1_50 ec26791_3356_1_55 ec26791_3356_1_65 (ec26791_3356_1_156 g (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51408)) (ec26791_3356_1_182 g)) (ec26791_3356_1_154 g ec26791_3356_1_13 ec26791_3356_1_50 ec26791_3356_1_102 (ec26791_3356_1_179 g))

theorem ec26791_3356_1_203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_55 ec26791_3356_1_65) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_202 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_3356_1_50 ec26791_3356_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec26791_3356_1_204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 127)) ec26791_3356_1_130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_130 Bool.false (nat_lit 127) (ec26791_3356_1_201 g)

theorem ec26791_3356_1_205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ (nat_lit 4505)) ec26791_3356_1_106) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_159 g ec26791_3356_1_106 Bool.false (nat_lit 4505) (ec26791_3356_1_203 g)

theorem ec26791_3356_1_206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) ec26791_3356_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_131 ec26791_3356_1_139) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_131 ec26791_3356_1_139 Bool.false Bool.false (ec26791_3356_1_204 g)

theorem ec26791_3356_1_209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_120 ec26791_3356_1_110) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_120 ec26791_3356_1_110 Bool.false Bool.false (ec26791_3356_1_159 g ec26791_3356_1_117 Bool.false (nat_lit 1535) (ec26791_3356_1_158 g ec26791_3356_1_50 ec26791_3356_1_10 ec26791_3356_1_64 ec26791_3356_1_97 (ec26791_3356_1_181 g) (ec26791_3356_1_154 g ec26791_3356_1_51 ec26791_3356_1_10 (ec26791_3356_1_149 g) (ec26791_3356_1_152 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec26791_3356_1_199 g)

theorem ec26791_3356_1_210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_67 ec26791_3356_1_108) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_67 ec26791_3356_1_108 Bool.true Bool.false (ec26791_3356_1_159 g ec26791_3356_1_60 Bool.true (nat_lit 4505) (ec26791_3356_1_157 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_16 (nat_lit 0) ec26791_3356_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_3356_1_155 g)) (ec26791_3356_1_154 g (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51408)) (ec26791_3356_1_182 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_3356_1_205 g)

theorem ec26791_3356_1_211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_116 ec26791_3356_1_114) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_190 g (ec26791_3356_1_196 g)

theorem ec26791_3356_1_212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_128 ec26791_3356_1_138) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_128 ec26791_3356_1_138 Bool.false Bool.false (ec26791_3356_1_159 g ec26791_3356_1_127 Bool.false (nat_lit 127) (ec26791_3356_1_158 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec26791_3356_1_10) ec26791_3356_1_11 ec26791_3356_1_99 ec26791_3356_1_96 (ec26791_3356_1_164 g (nat_lit 2) (ec26791_3356_1_167 g)) (ec26791_3356_1_154 g ec26791_3356_1_49 ec26791_3356_1_11 (ec26791_3356_1_147 g) (ec26791_3356_1_168 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)))) (ec26791_3356_1_209 g)

theorem ec26791_3356_1_214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_131 ec26791_3356_1_139) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_206 g (ec26791_3356_1_211 g)

theorem ec26791_3356_1_215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) ec26791_3356_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add ec26791_3356_1_148 ec26791_3356_1_151) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_162 g ec26791_3356_1_148 ec26791_3356_1_151 Bool.false Bool.false (ec26791_3356_1_214 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec56481_1645_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1645_1_20 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1645_1_22 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec56481_1645_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec56481_1645_1_25 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → ((OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)

@[reducible] noncomputable def ec56481_1645_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1645_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_12

@[reducible] noncomputable def ec56481_1645_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_16

@[reducible] noncomputable def ec56481_1645_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1645_1_7

@[reducible] noncomputable def ec56481_1645_1_31 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_1645_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec56481_1645_1_4

@[reducible] noncomputable def ec56481_1645_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_5

@[reducible] noncomputable def ec56481_1645_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_3

@[reducible] noncomputable def ec56481_1645_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_1645_1_4

@[reducible] noncomputable def ec56481_1645_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_22 g)

@[reducible] noncomputable def ec56481_1645_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_19 g)

@[reducible] noncomputable def ec56481_1645_1_43 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec56481_1645_1_22 g)

@[reducible] noncomputable def ec56481_1645_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_28

@[reducible] noncomputable def ec56481_1645_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_34

@[reducible] noncomputable def ec56481_1645_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1645_1_30

@[reducible] noncomputable def ec56481_1645_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35

@[reducible] noncomputable def ec56481_1645_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_29

@[reducible] noncomputable def ec56481_1645_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_33

@[reducible] noncomputable def ec56481_1645_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_54

@[reducible] noncomputable def ec56481_1645_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_48

@[reducible] noncomputable def ec56481_1645_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_57

@[reducible] noncomputable def ec56481_1645_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_60

@[reducible] noncomputable def ec56481_1645_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec56481_1645_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_9 (@OfNat.ofNat.{0} Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec56481_1645_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62

@[reducible] noncomputable def ec56481_1645_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_73

@[reducible] noncomputable def ec56481_1645_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_76

@[reducible] noncomputable def ec56481_1645_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872853401500))

@[reducible] noncomputable def ec56481_1645_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_72

@[reducible] noncomputable def ec56481_1645_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 589823002804940700))

@[reducible] noncomputable def ec56481_1645_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec56481_1645_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872846847900))

@[reducible] noncomputable def ec56481_1645_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_82 g)

@[reducible] noncomputable def ec56481_1645_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_98 g)

@[reducible] noncomputable def ec56481_1645_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g)

@[reducible] noncomputable def ec56481_1645_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_86

@[reducible] noncomputable def ec56481_1645_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_90

@[reducible] noncomputable def ec56481_1645_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_87

@[reducible] noncomputable def ec56481_1645_1_110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_77 g (ec56481_1645_1_44 ℓ)

@[reducible] noncomputable def ec56481_1645_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_105

@[reducible] noncomputable def ec56481_1645_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_104 g)

@[reducible] noncomputable def ec56481_1645_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_108

@[reducible] noncomputable def ec56481_1645_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_109

@[reducible] noncomputable def ec56481_1645_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_117

@[reducible] noncomputable def ec56481_1645_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_116

@[reducible] noncomputable def ec56481_1645_1_122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_110 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_111

@[reducible] noncomputable def ec56481_1645_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_1645_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_94

@[reducible] noncomputable def ec56481_1645_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_120

@[reducible] noncomputable def ec56481_1645_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_118

@[reducible] noncomputable def ec56481_1645_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_123

@[reducible] noncomputable def ec56481_1645_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_23 g) (ec56481_1645_1_115 g)

@[reducible] noncomputable def ec56481_1645_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec56481_1645_1_110 g ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec56481_1645_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_126

@[reducible] noncomputable def ec56481_1645_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))

@[reducible] noncomputable def ec56481_1645_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_132

@[reducible] noncomputable def ec56481_1645_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_127

@[reducible] noncomputable def ec56481_1645_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_82 g)

@[reducible] noncomputable def ec56481_1645_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)

@[reducible] noncomputable def ec56481_1645_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_139

@[reducible] noncomputable def ec56481_1645_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_136

@[reducible] noncomputable def ec56481_1645_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_140

@[reducible] noncomputable def ec56481_1645_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_144 g)

@[reducible] noncomputable def ec56481_1645_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1645_1_144 g)

@[reducible] noncomputable def ec56481_1645_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_145

@[reducible] noncomputable def ec56481_1645_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_56 (ec56481_1645_1_125 g)

@[reducible] noncomputable def ec56481_1645_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_146

@[reducible] noncomputable def ec56481_1645_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_148

@[reducible] noncomputable def ec56481_1645_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_161

@[reducible] noncomputable def ec56481_1645_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec56481_1645_1_144 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec56481_1645_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_159

@[reducible] noncomputable def ec56481_1645_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_156

@[reducible] noncomputable def ec56481_1645_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_167

@[reducible] noncomputable def ec56481_1645_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_44 ℓ) (ec56481_1645_1_144 g)

@[reducible] noncomputable def ec56481_1645_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_166

@[reducible] noncomputable def ec56481_1645_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_163

@[reducible] noncomputable def ec56481_1645_1_172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_77 g (ec56481_1645_1_144 g)

@[reducible] noncomputable def ec56481_1645_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_171

@[reducible] noncomputable def ec56481_1645_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 ec56481_1645_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1645_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 ec56481_1645_1_143 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1645_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_170

@[reducible] noncomputable def ec56481_1645_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_168

@[reducible] noncomputable def ec56481_1645_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1645_1_175 g)

@[reducible] noncomputable def ec56481_1645_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1645_1_174 g)

@[reducible] noncomputable def ec56481_1645_1_187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec56481_1645_1_32 ℓ) (ec56481_1645_1_141 g)

@[reducible] noncomputable def ec56481_1645_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_173

@[reducible] noncomputable def ec56481_1645_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_177

@[reducible] noncomputable def ec56481_1645_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_172 g)

@[reducible] noncomputable def ec56481_1645_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1645_1_172 g)

@[reducible] noncomputable def ec56481_1645_1_195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_1645_1_187 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_183 g)

@[reducible] noncomputable def ec56481_1645_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_184 g)

@[reducible] noncomputable def ec56481_1645_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_187 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_188

@[reducible] noncomputable def ec56481_1645_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_189

@[reducible] noncomputable def ec56481_1645_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_200

@[reducible] noncomputable def ec56481_1645_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_207

@[reducible] noncomputable def ec56481_1645_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_218

@[reducible] noncomputable def ec56481_1645_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_196 g) (ec56481_1645_1_20 g)

@[reducible] noncomputable def ec56481_1645_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_215

@[reducible] noncomputable def ec56481_1645_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1645_1_233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1645_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_221

@[reducible] noncomputable def ec56481_1645_1_239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1645_1_233 g)

@[reducible] noncomputable def ec56481_1645_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_77 g (ec56481_1645_1_187 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_231 g)

@[reducible] noncomputable def ec56481_1645_1_247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_233 g)

@[reducible] noncomputable def ec56481_1645_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_240 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_51 ec56481_1645_1_210 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1645_1_270 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1645_1_255 g)

@[reducible] noncomputable def ec56481_1645_1_273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_110 g ℓ) (ec56481_1645_1_172 g)

@[reducible] noncomputable def ec56481_1645_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_16 (ec56481_1645_1_175 g) ec56481_1645_1_91

@[reducible] noncomputable def ec56481_1645_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_12 (ec56481_1645_1_175 g) ec56481_1645_1_88

@[reducible] noncomputable def ec56481_1645_1_282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_5 (ec56481_1645_1_175 g) ec56481_1645_1_96

@[reducible] noncomputable def ec56481_1645_1_285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1645_1_270 g)

@[reducible] noncomputable def ec56481_1645_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_270 g)

@[reducible] noncomputable def ec56481_1645_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_152 g) ec56481_1645_1_149

@[reducible] noncomputable def ec56481_1645_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_285 g)

@[reducible] noncomputable def ec56481_1645_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec56481_1645_1_288 g)

@[reducible] noncomputable def ec56481_1645_1_301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_51 (ec56481_1645_1_9 (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec56481_1645_1_187 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ Real.exp (ec56481_1645_1_301 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_1645_1_4) :=
  ec56481_1645_1_31 ec56481_1645_1_214 ec56481_1645_1_94

@[reducible] noncomputable def ec56481_1645_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) ec56481_1645_1_62

@[reducible] noncomputable def ec56481_1645_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec56481_1645_1_3 (ec56481_1645_1_172 g) (ec56481_1645_1_135 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_192 g) ec56481_1645_1_149

@[reducible] noncomputable def ec56481_1645_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec56481_1645_1_56 ec56481_1645_1_311

@[reducible] noncomputable def ec56481_1645_1_361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1645_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec56481_1645_1_7 (ec56481_1645_1_187 g ℓ) (ec56481_1645_1_165 g)

@[reducible] noncomputable def ec56481_1645_1_385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_29 ec56481_1645_1_137 (ec56481_1645_1_276 g)

@[reducible] noncomputable def ec56481_1645_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_33 (ec56481_1645_1_152 g) (ec56481_1645_1_282 g)

@[reducible] noncomputable def ec56481_1645_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_28) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_28 (ec56481_1645_1_152 g) (ec56481_1645_1_280 g)

@[reducible] noncomputable def ec56481_1645_1_398 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1645_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec56481_1645_1_30 (ec56481_1645_1_44 ℓ) (ec56481_1645_1_361 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_430 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z t))) (ec56481_1645_1_239 g)))

@[reducible] noncomputable def ec56481_1645_1_439 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec56481_1645_1_34 (ec56481_1645_1_233 g) (ec56481_1645_1_325 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_48 ec56481_1645_1_137 (ec56481_1645_1_396 g)

@[reducible] noncomputable def ec56481_1645_1_448 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_60 ec56481_1645_1_137 (ec56481_1645_1_394 g)

@[reducible] noncomputable def ec56481_1645_1_449 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_305 g ℓ)))

@[reducible] noncomputable def ec56481_1645_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_57) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_57 ec56481_1645_1_214 (ec56481_1645_1_385 g)

@[reducible] noncomputable def ec56481_1645_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_76 (ec56481_1645_1_23 g) (ec56481_1645_1_448 g)

@[reducible] noncomputable def ec56481_1645_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_72 (ec56481_1645_1_23 g) (ec56481_1645_1_447 g)

@[reducible] noncomputable def ec56481_1645_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_475 g)

@[reducible] noncomputable def ec56481_1645_1_507 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_492 g)

@[reducible] noncomputable def ec56481_1645_1_514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec56481_1645_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec56481_1645_1_54 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_439 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_525 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_87) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_87 ec56481_1645_1_214 (ec56481_1645_1_483 g)

@[reducible] noncomputable def ec56481_1645_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_90 ec56481_1645_1_214 (ec56481_1645_1_484 g)

@[reducible] noncomputable def ec56481_1645_1_540 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_105 (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_507 g)

@[reducible] noncomputable def ec56481_1645_1_550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_108 (ec56481_1645_1_115 g) (ec56481_1645_1_536 g)

@[reducible] noncomputable def ec56481_1645_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_109) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_109 (ec56481_1645_1_115 g) (ec56481_1645_1_535 g)

@[reducible] noncomputable def ec56481_1645_1_552 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_111) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_111 (ec56481_1645_1_64 ℓ) (ec56481_1645_1_540 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_116 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_550 g)

@[reducible] noncomputable def ec56481_1645_1_562 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_117 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_551 g)

@[reducible] noncomputable def ec56481_1645_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_118) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_562 g)

@[reducible] noncomputable def ec56481_1645_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_561 g)

@[reducible] noncomputable def ec56481_1645_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_123) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_123 (ec56481_1645_1_244 g) (ec56481_1645_1_552 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_126 (ec56481_1645_1_98 g) (ec56481_1645_1_569 g)

@[reducible] noncomputable def ec56481_1645_1_581 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_127 (ec56481_1645_1_98 g) (ec56481_1645_1_568 g)

@[reducible] noncomputable def ec56481_1645_1_584 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_132) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_132 (ec56481_1645_1_197 g) (ec56481_1645_1_578 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_140 (ec56481_1645_1_192 g) (ec56481_1645_1_581 g)

@[reducible] noncomputable def ec56481_1645_1_589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_136 (ec56481_1645_1_294 g) (ec56481_1645_1_579 g)

@[reducible] noncomputable def ec56481_1645_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_139 (ec56481_1645_1_20 g) (ec56481_1645_1_584 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_148) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_148 (ec56481_1645_1_294 g) (ec56481_1645_1_586 g)

@[reducible] noncomputable def ec56481_1645_1_597 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_145) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_145 (ec56481_1645_1_247 g) (ec56481_1645_1_590 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_146 (ec56481_1645_1_270 g) (ec56481_1645_1_589 g)

@[reducible] noncomputable def ec56481_1645_1_602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_159) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_159 (ec56481_1645_1_20 g) (ec56481_1645_1_598 g)

@[reducible] noncomputable def ec56481_1645_1_604 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_156) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_156 (ec56481_1645_1_196 g) (ec56481_1645_1_597 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_161 (ec56481_1645_1_270 g) (ec56481_1645_1_595 g)

@[reducible] noncomputable def ec56481_1645_1_608 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_163) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_163 (ec56481_1645_1_20 g) (ec56481_1645_1_605 g)

@[reducible] noncomputable def ec56481_1645_1_609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_167 (ec56481_1645_1_22 g) (ec56481_1645_1_604 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_611 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_166) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_166 (ec56481_1645_1_247 g) (ec56481_1645_1_602 g)

@[reducible] noncomputable def ec56481_1645_1_613 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) ec56481_1645_1_168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) ec56481_1645_1_168 (ec56481_1645_1_174 g) (ec56481_1645_1_609 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_615 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_171) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_171 (ec56481_1645_1_247 g) (ec56481_1645_1_608 g)

@[reducible] noncomputable def ec56481_1645_1_616 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_170 (ec56481_1645_1_196 g) (ec56481_1645_1_611 g)

@[reducible] noncomputable def ec56481_1645_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_637 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_173) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_173 (ec56481_1645_1_196 g) (ec56481_1645_1_615 g)

@[reducible] noncomputable def ec56481_1645_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_177 (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_616 g)

@[reducible] noncomputable def ec56481_1645_1_639 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_188) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_188 (ec56481_1645_1_22 g) (ec56481_1645_1_637 g)

@[reducible] noncomputable def ec56481_1645_1_640 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_189) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_189 (ec56481_1645_1_22 g) (ec56481_1645_1_638 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_207) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_207 (ec56481_1645_1_199 g ℓ) (ec56481_1645_1_640 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_200) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_200 (ec56481_1645_1_288 g) (ec56481_1645_1_639 g)

@[reducible] noncomputable def ec56481_1645_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872846847900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872846847900) ec56481_1645_1_215) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872846847900) ec56481_1645_1_215 (ec56481_1645_1_255 g) (ec56481_1645_1_644 g)

@[reducible] noncomputable def ec56481_1645_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_218) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_218 (ec56481_1645_1_288 g) (ec56481_1645_1_643 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872846847900) ec56481_1645_1_225 (ec56481_1645_1_645 g)

@[reducible] noncomputable def ec56481_1645_1_663 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) ec56481_1645_1_221) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) ec56481_1645_1_221 (ec56481_1645_1_255 g) (ec56481_1645_1_646 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_1143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_195 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_240 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1645_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_361 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_413 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_110 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_187 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1164 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_430 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_305 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1166 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t)))

@[reducible] noncomputable def ec56481_1645_1_1167 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1164 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1165 g ℓ

@[reducible] noncomputable def ec56481_1645_1_1169 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec56481_1645_1_1166 g ℓ z

@[reducible] noncomputable def ec56481_1975_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_12 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec56481_1975_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec56481_1975_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1975_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_35

@[reducible] noncomputable def ec56481_1975_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) ec56481_1975_1_8

@[reducible] noncomputable def ec56481_1975_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) ec56481_1975_1_29

@[reducible] noncomputable def ec56481_1975_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) ec56481_1975_1_3

@[reducible] noncomputable def ec56481_1975_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1975_1_16

@[reducible] noncomputable def ec56481_1975_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_0

@[reducible] noncomputable def ec56481_1975_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_27

@[reducible] noncomputable def ec56481_1975_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_28 (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))

@[reducible] noncomputable def ec56481_1975_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) ec56481_1975_1_48

@[reducible] noncomputable def ec56481_1975_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) ec56481_1975_1_50

@[reducible] noncomputable def ec56481_1975_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_58

@[reducible] noncomputable def ec56481_1975_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_55

@[reducible] noncomputable def ec56481_1975_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_45

@[reducible] noncomputable def ec56481_1975_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1975_1_54

@[reducible] noncomputable def ec56481_1975_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_74

@[reducible] noncomputable def ec56481_1975_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_72

@[reducible] noncomputable def ec56481_1975_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_70

@[reducible] noncomputable def ec56481_1975_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_101

@[reducible] noncomputable def ec56481_1975_1_110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec56481_1975_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_104

@[reducible] noncomputable def ec56481_1975_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000000262148))

@[reducible] noncomputable def ec56481_1975_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621439999995805700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621439999995805700) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621439999995805700))

@[reducible] noncomputable def ec56481_1975_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_94

@[reducible] noncomputable def ec56481_1975_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec56481_1975_1_121 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261091424052324715264))

@[reducible] noncomputable def ec56481_1975_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004004))

@[reducible] noncomputable def ec56481_1975_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) (nat_lit 1) ec56481_1975_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198000000039801800))

@[reducible] noncomputable def ec56481_1975_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_105

@[reducible] noncomputable def ec56481_1975_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_114

@[reducible] noncomputable def ec56481_1975_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_119

@[reducible] noncomputable def ec56481_1975_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_138

@[reducible] noncomputable def ec56481_1975_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_136

@[reducible] noncomputable def ec56481_1975_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_149

@[reducible] noncomputable def ec56481_1975_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 ec56481_1975_1_79 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec56481_1975_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_150

@[reducible] noncomputable def ec56481_1975_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) ec56481_1975_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) ec56481_1975_1_3 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1975_1_122

@[reducible] noncomputable def ec56481_1975_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_157

@[reducible] noncomputable def ec56481_1975_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_153

@[reducible] noncomputable def ec56481_1975_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_167

@[reducible] noncomputable def ec56481_1975_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_173

@[reducible] noncomputable def ec56481_1975_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_177

@[reducible] noncomputable def ec56481_1975_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_178

@[reducible] noncomputable def ec56481_1975_1_205 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 (ec56481_1975_1_155 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec56481_1975_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1975_1_220 g)

@[reducible] noncomputable def ec56481_1975_1_234 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_91 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_1975_1_172

@[reducible] noncomputable def ec56481_1975_1_236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_222 g)

@[reducible] noncomputable def ec56481_1975_1_238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 ec56481_1975_1_182 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_1975_1_183

@[reducible] noncomputable def ec56481_1975_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1975_1_238 g)

@[reducible] noncomputable def ec56481_1975_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_245 g)

@[reducible] noncomputable def ec56481_1975_1_262 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) (ec56481_1975_1_239 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec56481_1975_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_203 (ec56481_1975_1_110 g)

@[reducible] noncomputable def ec56481_1975_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_97 (ec56481_1975_1_222 g)

@[reducible] noncomputable def ec56481_1975_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Max.max.{0} Real Real.instMax (ec56481_1975_1_222 g) ec56481_1975_1_61

@[reducible] noncomputable def ec56481_1975_1_286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_279 g)

@[reducible] noncomputable def ec56481_1975_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1975_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_28 (ec56481_1975_1_278 g)

@[reducible] noncomputable def ec56481_1975_1_296 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_97 (Real.exp (ec56481_1975_1_65 (ec56481_1975_1_65 (@ec56481_1975_1_9 (@ec56481_1975_1_43 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))) (ec56481_1975_1_63 g)) (ec56481_1975_1_23 g)))

@[reducible] noncomputable def ec56481_1975_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1975_1_294 g)

@[reducible] noncomputable def ec56481_1975_1_299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_294 g)

@[reducible] noncomputable def ec56481_1975_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Nat (ec56481_1975_1_296 g)

@[reducible] noncomputable def ec56481_1975_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_137 (ec56481_1975_1_152 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_1975_1_125)

@[reducible] noncomputable def ec56481_1975_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_295 g)

@[reducible] noncomputable def ec56481_1975_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec56481_1975_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_262 g)

@[reducible] noncomputable def ec56481_1975_1_308 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_137 (ec56481_1975_1_152 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec56481_1975_1_125)

@[reducible] noncomputable def ec56481_1975_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_297 g)

@[reducible] noncomputable def ec56481_1975_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) ec56481_1975_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) ec56481_1975_1_29 (ec56481_1975_1_222 g) ec56481_1975_1_115

@[reducible] noncomputable def ec56481_1975_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_65 ec56481_1975_1_264 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_1975_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_219 (ec56481_1975_1_90 (ec56481_1975_1_63 g) (ec56481_1975_1_23 g))

@[reducible] noncomputable def ec56481_1975_1_318 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_90 (ec56481_1975_1_219 (ec56481_1975_1_63 g)) (ec56481_1975_1_23 g)

@[reducible] noncomputable def ec56481_1975_1_319 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_1975_1_316 g)

@[reducible] noncomputable def ec56481_1975_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_71 (ec56481_1975_1_295 g)

@[reducible] noncomputable def ec56481_1975_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_319 g)

@[reducible] noncomputable def ec56481_1975_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004004) ec56481_1975_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004004) ec56481_1975_1_50 (ec56481_1975_1_220 g) (ec56481_1975_1_163 g)

@[reducible] noncomputable def ec56481_1975_1_328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1975_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec56481_1975_1_16 (ec56481_1975_1_279 g) ec56481_1975_1_120

@[reducible] noncomputable def ec56481_1975_1_329 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621439999995805700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621439999995805700) ec56481_1975_1_8) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621439999995805700) ec56481_1975_1_8 (ec56481_1975_1_279 g) ec56481_1975_1_117

@[reducible] noncomputable def ec56481_1975_1_330 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_303 g ec56481_1975_1_128

@[reducible] noncomputable def ec56481_1975_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_308 g ec56481_1975_1_130

@[reducible] noncomputable def ec56481_1975_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_303 g ec56481_1975_1_131

@[reducible] noncomputable def ec56481_1975_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_308 g ec56481_1975_1_128

@[reducible] noncomputable def ec56481_1975_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_303 g ec56481_1975_1_130

@[reducible] noncomputable def ec56481_1975_1_335 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_203 (ec56481_1975_1_234 g)

@[reducible] noncomputable def ec56481_1975_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_27 (ec56481_1975_1_286 g) ec56481_1975_1_124

@[reducible] noncomputable def ec56481_1975_1_337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec56481_1975_1_331 g)

@[reducible] noncomputable def ec56481_1975_1_338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec56481_1975_1_334 g)

@[reducible] noncomputable def ec56481_1975_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_35 (ec56481_1975_1_299 g) ec56481_1975_1_121

@[reducible] noncomputable def ec56481_1975_1_345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621439999995805700) ec56481_1975_1_46 (ec56481_1975_1_329 g)

@[reducible] noncomputable def ec56481_1975_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004004) ec56481_1975_1_69 (ec56481_1975_1_327 g)

@[reducible] noncomputable def ec56481_1975_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_58) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_58 (ec56481_1975_1_38 g) (ec56481_1975_1_336 g)

@[reducible] noncomputable def ec56481_1975_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_331 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_334 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_333 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000000262148) ec56481_1975_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000000262148) ec56481_1975_1_48 (ec56481_1975_1_236 g) (ec56481_1975_1_315 g)

@[reducible] noncomputable def ec56481_1975_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000000262148) ec56481_1975_1_67 (ec56481_1975_1_394 g)

@[reducible] noncomputable def ec56481_1975_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec56481_1975_1_55 (ec56481_1975_1_297 g) (ec56481_1975_1_306 g)

@[reducible] noncomputable def ec56481_1975_1_411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_70) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_70 ec56481_1975_1_180 (ec56481_1975_1_363 g)

@[reducible] noncomputable def ec56481_1975_1_412 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_308 g (ec56481_1975_1_332 g)

@[reducible] noncomputable def ec56481_1975_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_308 g (ec56481_1975_1_330 g)

@[reducible] noncomputable def ec56481_1975_1_414 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_308 g (ec56481_1975_1_334 g)

@[reducible] noncomputable def ec56481_1975_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_45) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_45 (ec56481_1975_1_254 g) (ec56481_1975_1_339 g)

@[reducible] noncomputable def ec56481_1975_1_418 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec56481_1975_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec56481_1975_1_54 (ec56481_1975_1_295 g) (ec56481_1975_1_328 g)

@[reducible] noncomputable def ec56481_1975_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_324 g (ec56481_1975_1_335 g)

@[reducible] noncomputable def ec56481_1975_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec56481_1975_1_75 (ec56481_1975_1_418 g)

@[reducible] noncomputable def ec56481_1975_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_74 (ec56481_1975_1_38 g) (ec56481_1975_1_417 g)

@[reducible] noncomputable def ec56481_1975_1_435 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_414 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_413 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_141 (ec56481_1975_1_412 g) ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_104 ec56481_1975_1_265 (ec56481_1975_1_411 g)

@[reducible] noncomputable def ec56481_1975_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_443 g)

@[reducible] noncomputable def ec56481_1975_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_94) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_94 ec56481_1975_1_265 (ec56481_1975_1_432 g)

@[reducible] noncomputable def ec56481_1975_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_119) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1975_1_447 g)

@[reducible] noncomputable def ec56481_1975_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_136 (ec56481_1975_1_236 g) (ec56481_1975_1_446 g)

@[reducible] noncomputable def ec56481_1975_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec56481_1975_1_72 (ec56481_1975_1_421 g) (ec56481_1975_1_407 g)

@[reducible] noncomputable def ec56481_1975_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_138) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_138 (ec56481_1975_1_238 g) (ec56481_1975_1_453 g)

@[reducible] noncomputable def ec56481_1975_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_150 (ec56481_1975_1_220 g) (ec56481_1975_1_456 g)

@[reducible] noncomputable def ec56481_1975_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec56481_1975_1_101 (ec56481_1975_1_295 g) (ec56481_1975_1_457 g)

@[reducible] noncomputable def ec56481_1975_1_470 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_149 (ec56481_1975_1_325 g) (ec56481_1975_1_458 g)

@[reducible] noncomputable def ec56481_1975_1_472 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_157) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_157 (ec56481_1975_1_325 g) (ec56481_1975_1_465 g)

@[reducible] noncomputable def ec56481_1975_1_474 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec56481_1975_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec56481_1975_1_105 (ec56481_1975_1_335 g) (ec56481_1975_1_467 g)

@[reducible] noncomputable def ec56481_1975_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g)

@[reducible] noncomputable def ec56481_1975_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_153) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_153 (ec56481_1975_1_316 g) (ec56481_1975_1_470 g)

@[reducible] noncomputable def ec56481_1975_1_487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_167 (ec56481_1975_1_316 g) (ec56481_1975_1_472 g)

@[reducible] noncomputable def ec56481_1975_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_173) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_173 (ec56481_1975_1_310 g) (ec56481_1975_1_486 g)

@[reducible] noncomputable def ec56481_1975_1_491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198000000039801800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198000000039801800) ec56481_1975_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198000000039801800) ec56481_1975_1_177 (ec56481_1975_1_304 g) (ec56481_1975_1_487 g)

@[reducible] noncomputable def ec56481_1975_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g)

@[reducible] noncomputable def ec56481_1975_1_506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261091424052324715264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261091424052324715264) ec56481_1975_1_178) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261091424052324715264) ec56481_1975_1_178 (ec56481_1975_1_294 g) (ec56481_1975_1_490 g)

@[reducible] noncomputable def ec56481_1975_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261091424052324715264) ec56481_1975_1_189 (ec56481_1975_1_506 g)

@[reducible] noncomputable def ec56481_2270_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec56481_2270_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_2270_1_19 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (c : Prop) → [h : Decidable c] → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ite.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)

@[reducible] noncomputable def ec56481_2270_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_2270_1_22 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → DecidableEq.{1} (Fin (ec56481_2270_1_6 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ instDecidableEqFin (ec56481_2270_1_6 g)

@[reducible] noncomputable def ec56481_2270_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_2270_1_28 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Fin (ec56481_2270_1_6 g) → Fin (ec56481_2270_1_6 g) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} (Fin (ec56481_2270_1_6 g))

@[reducible] noncomputable def ec56481_2270_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_2

@[reducible] noncomputable def ec56481_2270_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_9

@[reducible] noncomputable def ec56481_2270_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_25 g)

@[reducible] noncomputable def ec56481_2270_1_34 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Function.Injective.{1, 1} (Fin (ec56481_2270_1_6 g)) Nat

@[reducible] noncomputable def ec56481_2270_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_29

@[reducible] noncomputable def ec56481_2270_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_30

@[reducible] noncomputable def ec56481_2270_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_38

@[reducible] noncomputable def ec56481_2270_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_37

@[reducible] noncomputable def ec56481_2270_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_45

@[reducible] noncomputable def ec56481_2270_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 101990400020440404400))

@[reducible] noncomputable def ec56481_2270_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_44

@[reducible] noncomputable def ec56481_2270_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 512000021226800))

@[reducible] noncomputable def ec56481_2270_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_46

@[reducible] noncomputable def ec56481_2270_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_48

@[reducible] noncomputable def ec56481_2270_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_51

@[reducible] noncomputable def ec56481_2270_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_52

@[reducible] noncomputable def ec56481_2270_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_53

@[reducible] noncomputable def ec56481_2270_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_54

@[reducible] noncomputable def ec56481_2270_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_56

@[reducible] noncomputable def ec56481_2270_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_57

@[reducible] noncomputable def ec56481_2270_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_58

@[reducible] noncomputable def ec56481_2270_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_59

@[reducible] noncomputable def ec56481_2270_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_68

@[reducible] noncomputable def ec56481_2270_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_66

@[reducible] noncomputable def ec56481_2270_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_72

@[reducible] noncomputable def ec56481_2270_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_73

@[reducible] noncomputable def ec56481_2270_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_74

@[reducible] noncomputable def ec56481_2270_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_75

@[reducible] noncomputable def ec56481_2270_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_77

@[reducible] noncomputable def ec56481_2270_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_76

@[reducible] noncomputable def ec56481_2270_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 ec56481_2270_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_2270_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_79

@[reducible] noncomputable def ec56481_2270_1_87 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 (ec56481_2270_1_41 (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))) (ec56481_2270_1_4 (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)))) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))

@[reducible] noncomputable def ec56481_2270_1_88 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 ec56481_2270_1_70 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_2270_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_2270_1_88 g)

@[reducible] noncomputable def ec56481_2270_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_2270_1_83 g)

@[reducible] noncomputable def ec56481_2270_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_93 g)

@[reducible] noncomputable def ec56481_2270_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_94 g)

@[reducible] noncomputable def ec56481_2270_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_2 ec56481_2270_1_65 ec56481_2270_1_47

@[reducible] noncomputable def ec56481_2270_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_9 ec56481_2270_1_65 ec56481_2270_1_49

@[reducible] noncomputable def ec56481_2270_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_104 g) (ec56481_2270_1_14 g)

@[reducible] noncomputable def ec56481_2270_1_136 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_2270_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_2270_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_2270_1_41 (Real.exp (ec56481_2270_1_41 (ec56481_2270_1_13 (@OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))

@[reducible] noncomputable def ec56481_2270_1_145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_139 g)

@[reducible] noncomputable def ec56481_2270_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_136 g)

@[reducible] noncomputable def ec56481_2270_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_5 (ec56481_2270_1_139 g)

@[reducible] noncomputable def ec56481_2270_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 ec56481_2270_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec56481_2270_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec56481_2270_1_156 g)

@[reducible] noncomputable def ec56481_2270_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_157 g)

@[reducible] noncomputable def ec56481_2270_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_41 ec56481_2270_1_63 (ec56481_2270_1_139 g)

@[reducible] noncomputable def ec56481_2270_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_193 g)

@[reducible] noncomputable def ec56481_2270_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_30 ec56481_2270_1_115 ec56481_2270_1_126

@[reducible] noncomputable def ec56481_2270_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_29 ec56481_2270_1_115 ec56481_2270_1_124

@[reducible] noncomputable def ec56481_2270_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_38) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_38 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_210

@[reducible] noncomputable def ec56481_2270_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_211

@[reducible] noncomputable def ec56481_2270_1_232 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Fin (ec56481_2270_1_6 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Fin.mk (ec56481_2270_1_6 g) ec56481_2270_1_26 (@id.{0} (@LT.lt.{0} Nat instLTNat ec56481_2270_1_26 (ec56481_2270_1_6 g)) (@Mathlib.Meta.Positivity.nat_ceil_pos.{0} Real Real.semiring Real.linearOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp (ec56481_2270_1_87 g)) (Real.exp_pos (ec56481_2270_1_87 g))))

@[reducible] noncomputable def ec56481_2270_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_44 (ec56481_2270_1_148 g) (ec56481_2270_1_225 g)

@[reducible] noncomputable def ec56481_2270_1_265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_45) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_45 (ec56481_2270_1_164 g) (ec56481_2270_1_226 g)

@[reducible] noncomputable def ec56481_2270_1_267 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) ↦ And (ec56481_2270_1_34 g f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g)))))

@[reducible] noncomputable def ec56481_2270_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_48 (ec56481_2270_1_103 g) (ec56481_2270_1_261 g)

@[reducible] noncomputable def ec56481_2270_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_46) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_46 (ec56481_2270_1_156 g) (ec56481_2270_1_265 g)

@[reducible] noncomputable def ec56481_2270_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_52 (ec56481_2270_1_14 g) (ec56481_2270_1_279 g)

@[reducible] noncomputable def ec56481_2270_1_287 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_54 (ec56481_2270_1_88 g) (ec56481_2270_1_283 g)

@[reducible] noncomputable def ec56481_2270_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_51) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_51 (ec56481_2270_1_145 g) (ec56481_2270_1_281 g)

@[reducible] noncomputable def ec56481_2270_1_291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_53) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_53 (ec56481_2270_1_104 g) (ec56481_2270_1_288 g)

@[reducible] noncomputable def ec56481_2270_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_57) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_57 (ec56481_2270_1_145 g) (ec56481_2270_1_287 g)

@[reducible] noncomputable def ec56481_2270_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_56) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_56 (ec56481_2270_1_14 g) (ec56481_2270_1_291 g)

@[reducible] noncomputable def ec56481_2270_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_59) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_59 (ec56481_2270_1_104 g) (ec56481_2270_1_294 g)

@[reducible] noncomputable def ec56481_2270_1_298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_58) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_58 (ec56481_2270_1_83 g) (ec56481_2270_1_295 g)

@[reducible] noncomputable def ec56481_2270_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_68 (ec56481_2270_1_83 g) (ec56481_2270_1_297 g)

@[reducible] noncomputable def ec56481_2270_1_301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_66) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_66 ec56481_2270_1_67 (ec56481_2270_1_298 g)

@[reducible] noncomputable def ec56481_2270_1_302 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_73 ec56481_2270_1_24 (ec56481_2270_1_301 g)

@[reducible] noncomputable def ec56481_2270_1_305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_75) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_75 ec56481_2270_1_23 (ec56481_2270_1_302 g)

@[reducible] noncomputable def ec56481_2270_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_72 (ec56481_2270_1_194 g) (ec56481_2270_1_300 g)

@[reducible] noncomputable def ec56481_2270_1_308 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101990400020440404400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101990400020440404400) ec56481_2270_1_77) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101990400020440404400) ec56481_2270_1_77 ec56481_2270_1_17 (ec56481_2270_1_305 g)

@[reducible] noncomputable def ec56481_2270_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_74 ec56481_2270_1_18 (ec56481_2270_1_306 g)

@[reducible] noncomputable def ec56481_2270_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)

@[reducible] noncomputable def ec56481_2270_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_76 ec56481_2270_1_23 (ec56481_2270_1_310 g)

@[reducible] noncomputable def ec56481_2270_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) ec56481_2270_1_79) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) ec56481_2270_1_79 ec56481_2270_1_20 (ec56481_2270_1_325 g)

@[reducible] noncomputable def ec56481_2270_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)

@[reducible] noncomputable def ec56481_2270_1_563 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ Real.log (ec56481_2270_1_4 (f i))

@[reducible] noncomputable def ec56481_2270_1_564 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → Nat) → Fin (ec56481_2270_1_6 g) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (i : Fin (ec56481_2270_1_6 g)) ↦ Real.log (ec56481_2270_1_4 (f i))

@[reducible] noncomputable def ec56481_2270_1_565 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (i : Fin (ec56481_2270_1_6 g)) → Decidable (@Eq.{1} (Fin (ec56481_2270_1_6 g)) i (ec56481_2270_1_232 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : Fin (ec56481_2270_1_6 g)) ↦ ec56481_2270_1_22 g i (ec56481_2270_1_232 g)

@[reducible] noncomputable def ec56481_2270_1_566 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @ec56481_2270_1_19 g (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_565 g i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (z i)

@[reducible] noncomputable def ec56481_2270_1_568 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Fin (ec56481_2270_1_6 g) → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @Eq.{1} Prop (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (ec56481_2270_1_566 g z i))

namespace Labels

variable {g} (v : g.Labels)

section

@[reducible] noncomputable def ec56481_3462_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) (nat_lit 1)

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


