-- Prove2me | Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
-- name    : OAIQ844VE277
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:55:59.658598+00:00
-- url     : https://prove2.me/theorems/f69de07f-5ee0-5c6c-9a4d-a55912382623
-- title:
--   Definitions bundle OAIQ844VE277 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 143 declarations of OpenAI's Lean: 108 definitions and 35 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1244`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1401`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_258` and 68 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE268` and `OAIQ844VE270` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE290`, `OAIQ844VE291`, `OAIQ844VE292`, `OAIQ844VE293`, `OAIQ844VE294`, `OAIQ844VE295`, `OAIQ844VE296`, `OAIQ844VE297` and `OAIQ844VE298`.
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
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268
import Definitions.hex_54.hex_d1.Def_OAIQ844VE270

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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
theorem ec27162_7006_1_2135 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_951 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 (Nat.add ec27162_7006_1_514 ec27162_7006_1_719) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_951 (nat_lit 0) (ec27162_7006_1_168 ec27162_7006_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_7006_1_1296) (ec27162_7006_1_1297 ec27162_7006_1_37 ec27162_7006_1_951 ec27162_7006_1_429 ec27162_7006_1_1293) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1296 ec27162_7006_1_514 ec27162_7006_1_719 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1296 ec27162_7006_1_347 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1296 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_7006_1_1296) (ec27162_7006_1_1292 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_7006_1_1740) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1296 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_7006_1_157) ec27162_7006_1_951 ec27162_7006_1_337 ec27162_7006_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1296 ec27162_7006_1_157 ec27162_7006_1_192 (nat_lit 10000000000) (ec27162_7006_1_1297 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_7006_1_1740)) (ec27162_7006_1_1292 ec27162_7006_1_37 ec27162_7006_1_951 ec27162_7006_1_429 ec27162_7006_1_1293) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27162_7006_1_951 ec27162_7006_1_157 Bool.false (nat_lit 10000000000) (nat_lit 0) ec27162_7006_1_850)))

omit g in
theorem ec27162_7006_1_2137 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_951 B ec27162_7006_1_2135 (ec27162_7006_1_582 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2142 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_7006_1_83 B K).1 (ec27162_7006_1_766 A D κ H c B K g) (ec27162_7006_1_2137 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2237 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_6 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_587) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_587 (ec27162_7006_1_6 K) (ec27162_7006_1_1722 B K) (ec27162_7006_1_2216 B K)

omit g in
theorem ec27162_7006_1_2257 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_36 B)) ec27162_7006_1_1135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_6 K) (ec27162_7006_1_36 B))) (Nat.add ec27162_7006_1_1106 ec27162_7006_1_1135) :=
  fun (B K : Real) ↦ ec27162_7006_1_2028 B K (ec27162_7006_1_6 K) (ec27162_7006_1_36 B) ec27162_7006_1_1106 ec27162_7006_1_1135 (ec27162_7006_1_2237 B K)

omit g in
theorem ec27162_7006_1_2258 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_474 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_437) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_437 (ec27162_7006_1_474 B K) (ec27162_7006_1_1666 B K) (ec27162_7006_1_2238 B K)

omit g in
theorem ec27162_7006_1_2259 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (ec27162_7006_1_474 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_437) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_437 (ec27162_7006_1_474 B K) (ec27162_7006_1_1666 B K) (ec27162_7006_1_2238 B K)

omit g in
theorem ec27162_7006_1_2287 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (ec27162_7006_1_1129 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_344) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_344 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1375 B K) (ec27162_7006_1_2260 B K)

omit g in
theorem ec27162_7006_1_2289 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_1153 B K) ec27162_7006_1_1269 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_474 B K) (ec27162_7006_1_1153 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1076 ec27162_7006_1_1269) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2019 B K (ec27162_7006_1_474 B K) (ec27162_7006_1_1153 B K) ec27162_7006_1_1076 ec27162_7006_1_1269 (ec27162_7006_1_2258 B K)

omit g in
theorem ec27162_7006_1_2306 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_313 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_239) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_239 (ec27162_7006_1_313 B K) ec27162_7006_1_1173 (ec27162_7006_1_2288 B K)

omit g in
theorem ec27162_7006_1_2331 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_1129 B K) ec27162_7006_1_1062 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_313 B K) (ec27162_7006_1_1129 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1027 ec27162_7006_1_1062) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2019 B K (ec27162_7006_1_313 B K) (ec27162_7006_1_1129 B K) ec27162_7006_1_1027 ec27162_7006_1_1062 (ec27162_7006_1_2306 B K)

omit g in
theorem ec27162_7006_1_2348 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) ec27162_7006_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_19) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_19 ec27162_7006_1_297 ec27162_7006_1_484 (ec27162_7006_1_2330 B K)

omit g in
theorem ec27162_7006_1_2364 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 222732412)) (ec27162_7006_1_2347 B K)

omit g in
theorem ec27162_7006_1_2384 :
    ∀ (B K : Real), @Eq.{1} Real ec27162_7006_1_297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add (nat_lit 0) ec27162_7006_1_968) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_297 (nat_lit 0) ec27162_7006_1_968 (ec27162_7006_1_2018 B K) (ec27162_7006_1_2348 B K)

omit g in
theorem ec27162_7006_1_2385 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add (nat_lit 0) ec27162_7006_1_968) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2384 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit g in
theorem ec27162_7006_1_2403 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add (nat_lit 0) ec27162_7006_1_941) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2019 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_941 (ec27162_7006_1_2018 B K) (ec27162_7006_1_2364 B K)

omit g in
theorem ec27162_7006_1_2404 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add (nat_lit 0) ec27162_7006_1_941) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2403 B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_7006_1_2406 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_986) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_986 Bool.false (nat_lit 589823) (ec27162_7006_1_2385 B K)

omit g in
theorem ec27162_7006_1_2411 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 10146805)) ec27162_7006_1_957) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_957 Bool.true (nat_lit 10146805) (ec27162_7006_1_2404 B K)

omit g in
theorem ec27162_7006_1_2417 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1047 ec27162_7006_1_1435) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1047 ec27162_7006_1_1435 Bool.false Bool.false (ec27162_7006_1_2406 B K)

omit g in
theorem ec27162_7006_1_2462 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_474 B K) (ec27162_7006_1_1153 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1076 ec27162_7006_1_1269) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2289 B K (ec27162_7006_1_2015 B K ec27162_7006_1_772 (ec27162_7006_1_1153 B K) (ec27162_7006_1_1935 B K) (ec27162_7006_1_2190 B K))

omit g in
theorem ec27162_7006_1_2512 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_6 K) (ec27162_7006_1_36 B))) (Nat.add ec27162_7006_1_1106 ec27162_7006_1_1135) :=
  fun (B K : Real) ↦ ec27162_7006_1_2257 B K (ec27162_7006_1_2013 B K ec27162_7006_1_620 (ec27162_7006_1_36 B) (ec27162_7006_1_1744 B K) (ec27162_7006_1_2212 B K))

omit g in
theorem ec27162_7006_1_2514 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1185 ec27162_7006_1_1160) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2445 B K (ec27162_7006_1_1089 B K (ec27162_7006_1_1012 B K (ec27162_7006_1_221 (ec27162_7006_1_1241 B K) (Nat.add ec27162_7006_1_306 ec27162_7006_1_714) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) (nat_lit 0) ec27162_7006_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1336 B K)) (ec27162_7006_1_1337 B K ec27162_7006_1_53 (ec27162_7006_1_979 B K) (ec27162_7006_1_598 B K) (ec27162_7006_1_1341 B K)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1336 B K) ec27162_7006_1_306 ec27162_7006_1_714 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1336 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_313 B K) (nat_lit 0) ec27162_7006_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1336 B K)) (ec27162_7006_1_1338 B K (nat_lit 1) (ec27162_7006_1_313 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_7006_1_1776 B K)) (ec27162_7006_1_2142 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1336 B K) (ec27162_7006_1_313 B K) (ec27162_7006_1_1003 B K) ec27162_7006_1_242 ec27162_7006_1_408 (ec27162_7006_1_1337 B K (nat_lit 1) (ec27162_7006_1_313 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_7006_1_1776 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1336 B K) (ec27162_7006_1_979 B K) ec27162_7006_1_324 (nat_lit 10) (ec27162_7006_1_1338 B K ec27162_7006_1_53 (ec27162_7006_1_979 B K) (ec27162_7006_1_598 B K) (ec27162_7006_1_1341 B K))) (ec27162_7006_1_1589 B K))))))

omit g in
theorem ec27162_7006_1_2516 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_474 B K) ec27162_7006_1_1073 → @Eq.{1} Real (ec27162_7006_1_474 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_6 K) (ec27162_7006_1_36 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1504 ec27162_7006_1_1073) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_6 K) (ec27162_7006_1_36 B)) (ec27162_7006_1_474 B K) ec27162_7006_1_1504 ec27162_7006_1_1073 (ec27162_7006_1_2512 B K)

omit g in
theorem ec27162_7006_1_2521 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 9)) ec27162_7006_1_1553) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1553 Bool.false (nat_lit 9) (ec27162_7006_1_2514 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2580 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_313 B K) (ec27162_7006_1_1129 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1027 ec27162_7006_1_1062) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2331 B K (ec27162_7006_1_2287 B K)

omit g in
theorem ec27162_7006_1_2678 :
    ∀ (B K : Real), @Eq.{1} Real (ec27162_7006_1_474 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_6 K) (ec27162_7006_1_36 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1504 ec27162_7006_1_1073) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2516 B K (ec27162_7006_1_2259 B K)

omit g in
theorem ec27162_7006_1_2691 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1504 ec27162_7006_1_1073) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2678 B K ((ec27162_7006_1_83 B K).2.2.2.2.2.2.2.2.2.2.1 (ec27162_7006_1_2142 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2695 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_1691) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1691 Bool.false (nat_lit 589823) (ec27162_7006_1_2691 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2707 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1820 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1699 ec27162_7006_1_1820) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1699 ec27162_7006_1_1820 Bool.false Bool.true (ec27162_7006_1_2695 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_8072_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_8072_1_53

omit g in
@[reducible] noncomputable def ec27162_8072_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) ec27162_8072_1_91

omit g in
@[reducible] noncomputable def ec27162_8072_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_70

omit g in
@[reducible] noncomputable def ec27162_8072_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) ec27162_8072_1_31

omit g in
@[reducible] noncomputable def ec27162_8072_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_93

omit g in
@[reducible] noncomputable def ec27162_8072_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_47

omit g in
@[reducible] noncomputable def ec27162_8072_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9

omit g in
@[reducible] noncomputable def ec27162_8072_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_122

omit g in
@[reducible] noncomputable def ec27162_8072_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) ec27162_8072_1_28

omit g in
@[reducible] noncomputable def ec27162_8072_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) ec27162_8072_1_113

omit g in
@[reducible] noncomputable def ec27162_8072_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_8072_1_41

omit g in
@[reducible] noncomputable def ec27162_8072_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_8072_1_87

omit g in
@[reducible] noncomputable def ec27162_8072_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_8072_1_116

omit g in
@[reducible] noncomputable def ec27162_8072_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) ec27162_8072_1_101

omit g in
@[reducible] noncomputable def ec27162_8072_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27

omit g in
@[reducible] noncomputable def ec27162_8072_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_8072_1_45

omit g in
@[reducible] noncomputable def ec27162_8072_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_83

omit g in
@[reducible] noncomputable def ec27162_8072_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_8072_1_117

omit g in
@[reducible] noncomputable def ec27162_8072_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_8072_1_119

omit g in
@[reducible] noncomputable def ec27162_8072_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_8072_1_35

omit g in
@[reducible] noncomputable def ec27162_8072_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_232

omit g in
@[reducible] noncomputable def ec27162_8072_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_193

omit g in
@[reducible] noncomputable def ec27162_8072_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_232

omit g in
@[reducible] noncomputable def ec27162_8072_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_193

omit g in
@[reducible] noncomputable def ec27162_8072_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_217

omit g in
@[reducible] noncomputable def ec27162_8072_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_268 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_217

omit g in
@[reducible] noncomputable def ec27162_8072_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_220

omit g in
@[reducible] noncomputable def ec27162_8072_1_275 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_220

omit g in
@[reducible] noncomputable def ec27162_8072_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_8072_1_197

omit g in
theorem ec27162_8072_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec27162_8072_1_234

omit g in
theorem ec27162_8072_1_292 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.small A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_296 :
    Nat :=
  ec27162_8072_1_260 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_297 :
    Nat :=
  ec27162_8072_1_275 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_326 :
    Nat :=
  ec27162_8072_1_265 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_330 :
    Nat :=
  ec27162_8072_1_257 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_343 :
    Nat :=
  ec27162_8072_1_254 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_346 :
    Nat :=
  ec27162_8072_1_267 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_348 :
    Nat :=
  ec27162_8072_1_258 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_349 :
    Nat :=
  ec27162_8072_1_268 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_352 :
    Nat :=
  ec27162_8072_1_274 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_364 :
    Nat :=
  ec27162_8072_1_242 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_396 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_287

omit g in
@[reducible] noncomputable def ec27162_8072_1_403 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_287

omit g in
@[reducible] noncomputable def ec27162_8072_1_468 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_8072_1_297

omit g in
@[reducible] noncomputable def ec27162_8072_1_474 :
    Nat :=
  ec27162_8072_1_275 ec27162_8072_1_119

omit g in
@[reducible] noncomputable def ec27162_8072_1_477 :
    Nat :=
  Nat.mul (nat_lit 10808888131583) ec27162_8072_1_348

omit g in
@[reducible] noncomputable def ec27162_8072_1_478 :
    Nat :=
  ec27162_8072_1_396 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_479 :
    Nat :=
  ec27162_8072_1_403 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_489 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_330

omit g in
@[reducible] noncomputable def ec27162_8072_1_492 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_346

omit g in
@[reducible] noncomputable def ec27162_8072_1_493 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_346

omit g in
@[reducible] noncomputable def ec27162_8072_1_496 :
    Nat :=
  ec27162_8072_1_257 ec27162_8072_1_35

omit g in
@[reducible] noncomputable def ec27162_8072_1_497 :
    Nat :=
  ec27162_8072_1_267 ec27162_8072_1_12

omit g in
@[reducible] noncomputable def ec27162_8072_1_499 :
    Nat :=
  ec27162_8072_1_254 ec27162_8072_1_113

omit g in
@[reducible] noncomputable def ec27162_8072_1_513 :
    Nat :=
  ec27162_8072_1_274 ec27162_8072_1_119

omit g in
@[reducible] noncomputable def ec27162_8072_1_515 :
    Nat :=
  ec27162_8072_1_265 ec27162_8072_1_12

omit g in
@[reducible] noncomputable def ec27162_8072_1_517 :
    Nat :=
  ec27162_8072_1_260 ec27162_8072_1_117

omit g in
@[reducible] noncomputable def ec27162_8072_1_521 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_8072_1_364

omit g in
@[reducible] noncomputable def ec27162_8072_1_539 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_343

omit g in
@[reducible] noncomputable def ec27162_8072_1_542 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_296

omit g in
theorem ec27162_8072_1_567 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (@Finite.of_fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S))))) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.card_M A D κ H c B K S g

omit g in
@[reducible] noncomputable def ec27162_8072_1_607 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_497

omit g in
@[reducible] noncomputable def ec27162_8072_1_613 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_479

omit g in
@[reducible] noncomputable def ec27162_8072_1_618 :
    Nat :=
  ec27162_8072_1_403 ec27162_8072_1_87

omit g in
@[reducible] noncomputable def ec27162_8072_1_666 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_517

omit g in
@[reducible] noncomputable def ec27162_8072_1_672 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_515

omit g in
@[reducible] noncomputable def ec27162_8072_1_673 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_513

omit g in
@[reducible] noncomputable def ec27162_8072_1_718 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_497

omit g in
@[reducible] noncomputable def ec27162_8072_1_739 :
    Nat :=
  ec27162_8072_1_396 ec27162_8072_1_87

omit g in
@[reducible] noncomputable def ec27162_8072_1_764 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10808888131581)) ec27162_8072_1_539

omit g in
@[reducible] noncomputable def ec27162_8072_1_767 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec27162_8072_1_489

omit g in
@[reducible] noncomputable def ec27162_8072_1_819 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_739

omit g in
@[reducible] noncomputable def ec27162_8072_1_858 :
    Nat :=
  ec27162_8072_1_396 ec27162_8072_1_197

omit g in
@[reducible] noncomputable def ec27162_8072_1_889 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_8072_1_618

omit g in
@[reducible] noncomputable def ec27162_8072_1_903 :
    Nat :=
  ec27162_8072_1_403 ec27162_8072_1_197

omit g in
@[reducible] noncomputable def ec27162_8072_1_942 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_607

omit g in
@[reducible] noncomputable def ec27162_8072_1_989 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_858

omit g in
theorem ec27162_8072_1_1012 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Prod.casesOn.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1109 :
    Nat :=
  Nat.add ec27162_8072_1_326 ec27162_8072_1_718

omit g in
@[reducible] noncomputable def ec27162_8072_1_1116 :
    Nat :=
  Nat.add ec27162_8072_1_349 ec27162_8072_1_666

omit g in
@[reducible] noncomputable def ec27162_8072_1_1118 :
    Nat :=
  Nat.add ec27162_8072_1_672 ec27162_8072_1_346

omit g in
@[reducible] noncomputable def ec27162_8072_1_1120 :
    Nat :=
  Nat.add ec27162_8072_1_515 ec27162_8072_1_493

omit g in
@[reducible] noncomputable def ec27162_8072_1_1122 :
    Nat :=
  Nat.add ec27162_8072_1_477 ec27162_8072_1_499

omit g in
@[reducible] noncomputable def ec27162_8072_1_1135 :
    Nat :=
  Nat.add ec27162_8072_1_521 ec27162_8072_1_496

omit g in
@[reducible] noncomputable def ec27162_8072_1_1244 :
    Nat :=
  Nat.add ec27162_8072_1_613 ec27162_8072_1_819

omit g in
@[reducible] noncomputable def ec27162_8072_1_1313 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec27162_8072_1_1244

omit g in
@[reducible] noncomputable def ec27162_8072_1_1321 :
    Nat :=
  Nat.add ec27162_8072_1_889 ec27162_8072_1_989

omit g in
@[reducible] noncomputable def ec27162_8072_1_1401 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1321

omit g in
theorem ec27162_8072_1_2013 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1671 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_793 H c) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1671 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_793 H c) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_1671 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1671 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_793 H c) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_793 H c) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1671 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_793 H c)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1671 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_793 H c)))))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)).2.2.2.2.2.2

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_339 :
    Nat :=
  ec24948_3334_1_297 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_1829 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_723) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_723 (ec24948_3334_1_535 g) (ec24948_3334_1_1821 g a A)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


