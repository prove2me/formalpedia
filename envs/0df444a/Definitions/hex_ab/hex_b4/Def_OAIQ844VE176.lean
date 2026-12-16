-- Prove2me | Definitions.hex_ab.hex_b4.Def_OAIQ844VE176
-- name    : OAIQ844VE176
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:17:02.540665+00:00
-- url     : https://prove2.me/theorems/abb4bdb0-6a5d-5bba-b8dc-bcf08eb96e3b
-- title:
--   Definitions bundle OAIQ844VE176 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 63 declarations of OpenAI's Lean: 2 definitions and 61 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_6`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE149`, `OAIQ844VE154`, `OAIQ844VE155`, `OAIQ844VE156`, `OAIQ844VE157` and `OAIQ844VE158` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE193`, `OAIQ844VE194`, `OAIQ844VE195` and `OAIQ844VE199`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8b.hex_c8.Def_OAIQ844VE149
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
import Definitions.hex_24.hex_6f.Def_OAIQ844VE156
import Definitions.hex_c5.hex_59.Def_OAIQ844VE157
import Definitions.hex_52.hex_52.Def_OAIQ844VE158

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

omit g in
theorem ec27162_4222_1_1519 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1271 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064840)) (ec27162_4222_1_1502 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1581 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_479 (ec27162_4222_1_1475 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_479 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1475 A D κ H c B S) (ec27162_4222_1_1507 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1582 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_479) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_479 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1475 A D κ H c B S) (ec27162_4222_1_1507 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1596 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_463 (ec27162_4222_1_1472 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_463 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1472 A D κ H c B S) (ec27162_4222_1_1581 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1607 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_437 (ec27162_4222_1_1471 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_437 (ec27162_4222_1_77 A) (ec27162_4222_1_1471 A D κ H c B S) (ec27162_4222_1_1596 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1621 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_399 (ec27162_4222_1_1467 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_399 A (ec27162_4222_1_1467 A D κ H c B S) (ec27162_4222_1_1607 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1632 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_370 (ec27162_4222_1_1463 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_370 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1463 A D κ H c B S) (ec27162_4222_1_1621 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1654 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1342 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 ec27162_4222_1_290) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_290 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1391 A D κ H c B S) (ec27162_4222_1_1632 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1693 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S))) (Nat.mul (nat_lit 2) ec27162_4222_1_663) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1515 A D κ H c B S (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_663 (nat_lit 2) (ec27162_4222_1_1654 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2183 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S

omit g in
theorem ec27162_4222_1_2184 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_78 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1360 A D κ H c S

omit g in
theorem ec27162_4222_1_2188 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_996 A D κ H c S

omit g in
theorem ec27162_4222_1_2189 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629173657604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629173657604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_78 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_993 A D κ H c S

omit g in
theorem ec27162_4222_1_2191 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1063 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1063 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1083 A D κ H c B S

omit g in
theorem ec27162_4222_1_2192 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_434 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1368 A D κ H c B S

omit g in
theorem ec27162_4222_1_2193 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) ec27162_4222_1_70 (ec27162_4222_1_961 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1326 A D κ H c B S

omit g in
theorem ec27162_4222_1_2194 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_434 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1370 A D κ H c B S

omit g in
theorem ec27162_4222_1_2195 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_121 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1067 A D κ H c B S

omit g in
theorem ec27162_4222_1_2196 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_121 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1064 A D κ H c B S

omit g in
theorem ec27162_4222_1_2201 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) ec27162_4222_1_23 ec27162_4222_1_294 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1405 A D κ H c S

omit g in
theorem ec27162_4222_1_2204 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1208 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1217 A D κ H c S

omit g in
theorem ec27162_4222_1_2205 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1209 A D κ H c S

omit g in
theorem ec27162_4222_1_2207 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1210 A D κ H c S

omit g in
theorem ec27162_4222_1_2209 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1211 A D κ H c S

omit g in
theorem ec27162_4222_1_2212 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1481 A D κ H c B S

omit g in
theorem ec27162_4222_1_2213 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1271 A D κ H c B S

omit g in
theorem ec27162_4222_1_2214 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S

omit g in
theorem ec27162_4222_1_2215 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1487 A D κ H c B S

omit g in
theorem ec27162_4222_1_2216 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1519 A D κ H c B S

omit g in
theorem ec27162_4222_1_2217 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) ec27162_4222_1_102 ec27162_4222_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102) (Nat.mul n ec27162_4222_1_282) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1294 A D κ H c B S

omit g in
theorem ec27162_4222_1_2218 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1273 A D κ H c B S

omit g in
theorem ec27162_4222_1_2219 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S

omit g in
theorem ec27162_4222_1_2220 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_138 (ec27162_4222_1_825 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1454 A D κ H c B S

omit g in
theorem ec27162_4222_1_2222 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1270 A D κ H c B S

omit g in
theorem ec27162_4222_1_2223 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1278 A D κ H c B S

omit g in
theorem ec27162_4222_1_2226 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1275 A D κ H c B S

omit g in
theorem ec27162_4222_1_2228 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_2206 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_4222_1_2206 A D κ H c S) B h

omit g in
theorem ec27162_4222_1_2229 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_2206 A D κ H c S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false B (ec27162_4222_1_2206 A D κ H c S) (ec27162_4222_1_2228 A D κ H c B S h) (ec27162_4222_1_2227 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_2230 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_2206 A D κ H c S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_4222_1_2206 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_4222_1_2227 A D κ H c B K g)) (ec27162_4222_1_2228 A D κ H c B S h)

omit g in
theorem ec27162_4222_1_2231 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2209 A D κ H c S

omit g in
theorem ec27162_4222_1_2234 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2205 A D κ H c S

omit g in
theorem ec27162_4222_1_2237 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2207 A D κ H c S

omit g in
theorem ec27162_4222_1_2238 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1208 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2204 A D κ H c S

omit g in
theorem ec27162_4222_1_2241 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) ec27162_4222_1_23 ec27162_4222_1_294 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2201 A D κ H c S

omit g in
theorem ec27162_4222_1_2242 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_138 (ec27162_4222_1_825 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2220 A D κ H c B S

omit g in
theorem ec27162_4222_1_2243 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2214 A D κ H c B S

omit g in
theorem ec27162_4222_1_2245 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2212 A D κ H c B S

omit g in
theorem ec27162_4222_1_2246 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) ec27162_4222_1_102 ec27162_4222_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102) (Nat.mul n ec27162_4222_1_282) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2217 A D κ H c B S

omit g in
theorem ec27162_4222_1_2247 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2218 A D κ H c B S

omit g in
theorem ec27162_4222_1_2249 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1269 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2223 A D κ H c B S

omit g in
theorem ec27162_4222_1_2250 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1269 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2226 A D κ H c B S

omit g in
theorem ec27162_4222_1_2251 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2216 A D κ H c B S

omit g in
theorem ec27162_4222_1_2253 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2219 A D κ H c B S

omit g in
theorem ec27162_4222_1_2254 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2222 A D κ H c B S

omit g in
theorem ec27162_4222_1_2255 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2213 A D κ H c B S

omit g in
theorem ec27162_4222_1_2256 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2215 A D κ H c B S

omit g in
theorem ec27162_4222_1_2257 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_2206 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ ec27162_4222_1_2228 A D κ H c B S h

omit g in
theorem ec27162_4222_1_2258 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_2206 A D κ H c S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ ec27162_4222_1_2230 A D κ H c B K S g h

omit g in
theorem ec27162_4222_1_2259 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_2206 A D κ H c S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ ec27162_4222_1_2229 A D κ H c B K S g h

end Setup

lemma atom_congr {x y : S.σ → ℤ} {q : ℤ}
    (h : ∀ j, x j ≡ y j [ZMOD q]) (i : M S) :
    atom S x i ≡ atom S y i [ZMOD q] := by
  simp only [atom, Pi.smul_apply, smul_eq_mul, evalVec_prod]
  exact (h _).mul (Finset.prod_hom_rel (by rfl) fun _ _ _ => ((h _).pow _).mul)

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_0

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec96553_2064_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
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

theorem ec74239_1292_1_172 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


