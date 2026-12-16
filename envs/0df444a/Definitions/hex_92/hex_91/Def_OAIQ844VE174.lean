-- Prove2me | Definitions.hex_92.hex_91.Def_OAIQ844VE174
-- name    : OAIQ844VE174
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:01.886324+00:00
-- url     : https://prove2.me/theorems/92916606-cea0-5873-8775-5e8e5fa91cfa
-- title:
--   Definitions bundle OAIQ844VE174 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 53 declarations of OpenAI's Lean: 2 definitions and 51 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_73`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE148`, `OAIQ844VE154`, `OAIQ844VE155` and `OAIQ844VE156` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE191`, `OAIQ844VE192`, `OAIQ844VE193`, `OAIQ844VE194`, `OAIQ844VE195` and `OAIQ844VE196`.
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
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
import Definitions.hex_24.hex_6f.Def_OAIQ844VE156

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_4222_1_1401 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 ec27162_4222_1_8 ec27162_4222_1_787 :=
  ec27162_4222_1_1040 ec27162_4222_1_8 ec27162_4222_1_102 ec27162_4222_1_787 ec27162_4222_1_1321

omit g in
theorem ec27162_4222_1_1499 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_396 (ec27162_4222_1_1307 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_396 (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_1307 A D κ H c B S) (ec27162_4222_1_1372 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1561 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_521 ec27162_4222_1_473) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_473 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1385 A D κ H c S) (ec27162_4222_1_1524 A D κ H c S)

omit g in
theorem ec27162_4222_1_1592 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_646 (ec27162_4222_1_1528 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_646 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1528 A D κ H c B S) (ec27162_4222_1_1533 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1614 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_604 (ec27162_4222_1_1523 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_604 (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1523 A D κ H c B S) (ec27162_4222_1_1592 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1635 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_588 (ec27162_4222_1_1517 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_588 (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1517 A D κ H c B S) (ec27162_4222_1_1614 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_1044 (Nat.add ec27162_4222_1_363 ec27162_4222_1_405) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_1044 ec27162_4222_1_180 ec27162_4222_1_97 ec27162_4222_1_363 ec27162_4222_1_405 (ec27162_4222_1_1048 ec27162_4222_1_102 ec27162_4222_1_321 (nat_lit 5865) (ec27162_4222_1_1045 ec27162_4222_1_8 ec27162_4222_1_102 ec27162_4222_1_787 ec27162_4222_1_1321)) (ec27162_4222_1_1047 ec27162_4222_1_58 ec27162_4222_1_380 (nat_lit 256) (ec27162_4222_1_1042 ec27162_4222_1_68 ec27162_4222_1_58 ec27162_4222_1_891 ec27162_4222_1_1041)) ec27162_4222_1_1665

omit g in
theorem ec27162_4222_1_1689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_1044 ec27162_4222_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_1044 (Nat.add ec27162_4222_1_578 ec27162_4222_1_537) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_1044 ec27162_4222_1_578 ec27162_4222_1_537 Bool.true Bool.false ec27162_4222_1_1686

omit g in
theorem ec27162_4222_1_1691 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_568 (ec27162_4222_1_1500 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_568 (ec27162_4222_1_1306 A D κ H c S) (ec27162_4222_1_1500 A D κ H c B S) (ec27162_4222_1_1635 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_1044 (Nat.add ec27162_4222_1_578 ec27162_4222_1_537) (Bool.or Bool.true Bool.false) :=
  ec27162_4222_1_1689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_1044 ec27162_4222_1_495 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_4222_1_1044 ec27162_4222_1_58 ec27162_4222_1_703 ec27162_4222_1_383 ec27162_4222_1_248 (ec27162_4222_1_1045 ec27162_4222_1_68 ec27162_4222_1_58 ec27162_4222_1_891 ec27162_4222_1_1041) (ec27162_4222_1_1042 (nat_lit 1) ec27162_4222_1_703 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_4222_1_1401) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec27162_4222_1_672 Bool.false (nat_lit 10000000000) (nat_lit 1) ec27162_4222_1_587)))

omit g in
theorem ec27162_4222_1_1726 :
    @LT.lt.{0} Real Real.instLT ec27162_4222_1_180 ec27162_4222_1_739 :=
  ec27162_4222_1_218 ec27162_4222_1_983 (Nat.add ec27162_4222_1_578 ec27162_4222_1_537) ec27162_4222_1_180 ec27162_4222_1_739 (Nat.mul (nat_lit 5865) ec27162_4222_1_286) (Nat.mul (nat_lit 256) ec27162_4222_1_204) (ec27162_4222_1_1047 ec27162_4222_1_102 ec27162_4222_1_286 (nat_lit 5865) (ec27162_4222_1_1042 ec27162_4222_1_8 ec27162_4222_1_102 ec27162_4222_1_787 ec27162_4222_1_1321)) (ec27162_4222_1_1048 ec27162_4222_1_703 ec27162_4222_1_204 (nat_lit 256) (ec27162_4222_1_1045 (nat_lit 1) ec27162_4222_1_703 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_4222_1_1401)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_4222_1_1708

omit g in
theorem ec27162_4222_1_1731 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_533 (ec27162_4222_1_1495 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_533 (ec27162_4222_1_77 A) (ec27162_4222_1_1495 A D κ H c B S) (ec27162_4222_1_1691 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1743 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1026 A) (Nat.add ec27162_4222_1_280 ec27162_4222_1_388) Bool.true :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1026 A) ec27162_4222_1_180 ec27162_4222_1_739 ec27162_4222_1_280 ec27162_4222_1_388 (ec27162_4222_1_1043 A ec27162_4222_1_102 ec27162_4222_1_204 (nat_lit 5865) (ec27162_4222_1_1030 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1396 A))) (ec27162_4222_1_1038 A ec27162_4222_1_703 ec27162_4222_1_286 (nat_lit 256) (ec27162_4222_1_1033 A ec27162_4222_1_8 ec27162_4222_1_703 ec27162_4222_1_284 (ec27162_4222_1_1320 A))) ec27162_4222_1_1726

omit g in
theorem ec27162_4222_1_1744 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1026 A) ec27162_4222_1_569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1026 A) (Nat.add ec27162_4222_1_534 ec27162_4222_1_569) (Bool.or Bool.true Bool.false) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1026 A) ec27162_4222_1_534 ec27162_4222_1_569 Bool.true Bool.false (ec27162_4222_1_1743 A)

omit g in
theorem ec27162_4222_1_1765 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_496 (ec27162_4222_1_1459 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_496 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1459 A D κ H c B S) (ec27162_4222_1_1731 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1787 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1026 A) (Nat.add ec27162_4222_1_534 ec27162_4222_1_569) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1744 A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1026 A) ec27162_4222_1_527 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1026 A) ec27162_4222_1_703 (ec27162_4222_1_35 A) ec27162_4222_1_321 ec27162_4222_1_380 (ec27162_4222_1_1030 A ec27162_4222_1_8 ec27162_4222_1_703 ec27162_4222_1_284 (ec27162_4222_1_1320 A)) (ec27162_4222_1_1033 A ec27162_4222_1_68 (ec27162_4222_1_35 A) ec27162_4222_1_897 (ec27162_4222_1_1037 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27162_4222_1_672 A (ec27162_4222_1_216 A D κ H c B K g) ec27162_4222_1_1548)))

omit g in
theorem ec27162_4222_1_1801 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_480 (ec27162_4222_1_1455 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_480 (ec27162_4222_1_11 A) (ec27162_4222_1_1455 A D κ H c B S) (ec27162_4222_1_1765 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1802 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_11 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_480) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_480 (ec27162_4222_1_11 A) (ec27162_4222_1_1455 A D κ H c B S) (ec27162_4222_1_1765 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1808 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_4222_1_180 (ec27162_4222_1_95 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_218 (ec27162_4222_1_980 A) ec27162_4222_1_898 ec27162_4222_1_180 (ec27162_4222_1_95 A) ec27162_4222_1_308 ec27162_4222_1_400 (ec27162_4222_1_1038 A ec27162_4222_1_102 ec27162_4222_1_248 (nat_lit 5865) (ec27162_4222_1_1033 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1396 A))) (ec27162_4222_1_1043 A (ec27162_4222_1_35 A) ec27162_4222_1_383 (nat_lit 256) (ec27162_4222_1_1030 A ec27162_4222_1_68 (ec27162_4222_1_35 A) ec27162_4222_1_897 (ec27162_4222_1_1037 A))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1787 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1817 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_709 A) (Nat.add ec27162_4222_1_280 ec27162_4222_1_405) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_709 A) ec27162_4222_1_180 (ec27162_4222_1_95 A) ec27162_4222_1_280 ec27162_4222_1_405 (ec27162_4222_1_730 A ec27162_4222_1_102 ec27162_4222_1_204 (nat_lit 5865) (ec27162_4222_1_706 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1264 A))) (ec27162_4222_1_744 A (ec27162_4222_1_35 A) ec27162_4222_1_380 (nat_lit 256) (ec27162_4222_1_707 A ec27162_4222_1_68 (ec27162_4222_1_35 A) (ec27162_4222_1_468 A) (ec27162_4222_1_704 A))) (ec27162_4222_1_1808 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1819 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_709 A) ec27162_4222_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_709 A) (Nat.add ec27162_4222_1_560 ec27162_4222_1_572) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_709 A) ec27162_4222_1_560 ec27162_4222_1_572 Bool.true Bool.false (ec27162_4222_1_1817 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1831 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_111 A) ec27162_4222_1_903 → @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_918 ec27162_4222_1_903) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1538 A D κ H c B S (ec27162_4222_1_11 A) (ec27162_4222_1_111 A) ec27162_4222_1_918 ec27162_4222_1_903 (ec27162_4222_1_1802 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1836 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_449 (ec27162_4222_1_1453 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_449 (ec27162_4222_1_111 A) (ec27162_4222_1_1453 A D κ H c B S) (ec27162_4222_1_1801 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1837 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_111 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_449) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_449 (ec27162_4222_1_111 A) (ec27162_4222_1_1453 A D κ H c B S) (ec27162_4222_1_1801 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1846 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_709 A) (Nat.add ec27162_4222_1_560 ec27162_4222_1_572) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1819 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_709 A) ec27162_4222_1_528 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_709 A) (ec27162_4222_1_35 A) (ec27162_4222_1_55 A) ec27162_4222_1_383 ec27162_4222_1_286 (ec27162_4222_1_706 A ec27162_4222_1_68 (ec27162_4222_1_35 A) (ec27162_4222_1_468 A) (ec27162_4222_1_704 A)) (ec27162_4222_1_707 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1155 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A) (ec27162_4222_1_1550 A D κ H c B K g))))

omit g in
theorem ec27162_4222_1_1855 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_4222_1_180 (ec27162_4222_1_118 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_218 (ec27162_4222_1_596 A) (Nat.add ec27162_4222_1_560 ec27162_4222_1_572) ec27162_4222_1_180 (ec27162_4222_1_118 A) ec27162_4222_1_308 (Nat.mul (nat_lit 256) ec27162_4222_1_321) (ec27162_4222_1_744 A ec27162_4222_1_102 ec27162_4222_1_248 (nat_lit 5865) (ec27162_4222_1_707 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1264 A))) (ec27162_4222_1_730 A (ec27162_4222_1_55 A) ec27162_4222_1_321 (nat_lit 256) (ec27162_4222_1_706 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1155 A))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1846 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1860 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_427 (ec27162_4222_1_1289 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_427 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1289 A D κ H c B S) (ec27162_4222_1_1836 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1861 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_427) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_427 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1289 A D κ H c B S) (ec27162_4222_1_1836 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1862 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_888 A) (Nat.add ec27162_4222_1_280 ec27162_4222_1_388) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_888 A) ec27162_4222_1_180 (ec27162_4222_1_118 A) ec27162_4222_1_280 ec27162_4222_1_388 (ec27162_4222_1_892 A ec27162_4222_1_102 ec27162_4222_1_204 (nat_lit 5865) (ec27162_4222_1_880 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1325 A))) (ec27162_4222_1_896 A (ec27162_4222_1_55 A) ec27162_4222_1_286 (nat_lit 256) (ec27162_4222_1_884 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1244 A))) (ec27162_4222_1_1855 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1863 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_888 A) ec27162_4222_1_569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_888 A) (Nat.add ec27162_4222_1_534 ec27162_4222_1_569) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_888 A) ec27162_4222_1_534 ec27162_4222_1_569 Bool.true Bool.false (ec27162_4222_1_1862 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1864 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_393 (ec27162_4222_1_1263 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_393 B (ec27162_4222_1_1263 A D κ H c B S) (ec27162_4222_1_1860 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1865 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_393) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_393 B (ec27162_4222_1_1263 A D κ H c B S) (ec27162_4222_1_1860 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1866 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_393) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_393 B (ec27162_4222_1_1263 A D κ H c B S) (ec27162_4222_1_1860 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1877 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_349 (ec27162_4222_1_1242 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1537 A D κ H c B S ec27162_4222_1_349 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1242 A D κ H c B S) (ec27162_4222_1_1864 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1879 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_881 → @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_1363 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_872 ec27162_4222_1_881) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S B (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_872 ec27162_4222_1_881 (ec27162_4222_1_1865 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1885 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1135 A D κ H c S)) (Nat.mul (nat_lit 8) ec27162_4222_1_1002) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (Nat.add (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1002) ec27162_4222_1_881)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) ec27162_4222_1_881 (Nat.mul (nat_lit 8) ec27162_4222_1_1002) (ec27162_4222_1_1861 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1886 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_888 A) (Nat.add ec27162_4222_1_534 ec27162_4222_1_569) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1863 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_888 A) ec27162_4222_1_527 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_888 A) (ec27162_4222_1_55 A) (ec27162_4222_1_435 A) ec27162_4222_1_321 ec27162_4222_1_380 (ec27162_4222_1_880 A ec27162_4222_1_8 (ec27162_4222_1_55 A) ec27162_4222_1_284 (ec27162_4222_1_1244 A)) (ec27162_4222_1_884 A ec27162_4222_1_68 (ec27162_4222_1_435 A) (ec27162_4222_1_468 A) (ec27162_4222_1_882 A)) (ec27162_4222_1_94 (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_409 A) (ec27162_4222_1_1551 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) (Nat.add ec27162_4222_1_659 ec27162_4222_1_327) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_409 A) ec27162_4222_1_288 ec27162_4222_1_375 (ec27162_4222_1_1313 A) (ec27162_4222_1_1236 A) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec27162_4222_1_867 A ec27162_4222_1_659 ec27162_4222_1_327 Bool.false Bool.false (ec27162_4222_1_1496 A) (ec27162_4222_1_866 A ec27162_4222_1_124 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_255 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_4222_1_851 A) ec27162_4222_1_102 ec27162_4222_1_255 (ec27162_4222_1_1358 A)) (ec27162_4222_1_864 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306 (Nat.add (nat_lit 0) ec27162_4222_1_93) ec27162_4222_1_124 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_50 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec27162_4222_1_416) ec27162_4222_1_429 (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_414 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_93 ec27162_4222_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec27162_4222_1_416) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit g in
theorem ec27162_4222_1_1896 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_4222_1_180 (ec27162_4222_1_460 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_218 (ec27162_4222_1_798 A) ec27162_4222_1_898 ec27162_4222_1_180 (ec27162_4222_1_460 A) ec27162_4222_1_308 ec27162_4222_1_400 (ec27162_4222_1_896 A ec27162_4222_1_102 ec27162_4222_1_248 (nat_lit 5865) (ec27162_4222_1_884 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_4222_1_1325 A))) (ec27162_4222_1_892 A (ec27162_4222_1_435 A) ec27162_4222_1_383 (nat_lit 256) (ec27162_4222_1_880 A ec27162_4222_1_68 (ec27162_4222_1_435 A) (ec27162_4222_1_468 A) (ec27162_4222_1_882 A))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1886 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1902 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_740 A) (Nat.add ec27162_4222_1_243 ec27162_4222_1_313) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_748 A ec27162_4222_1_180 (ec27162_4222_1_460 A) ec27162_4222_1_243 ec27162_4222_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_740 A) ec27162_4222_1_102 ec27162_4222_1_129 (nat_lit 5865) (ec27162_4222_1_743 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24484)) (ec27162_4222_1_1173 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_740 A) (ec27162_4222_1_435 A) ec27162_4222_1_244 (nat_lit 256) (ec27162_4222_1_742 A ec27162_4222_1_0 (ec27162_4222_1_435 A) ec27162_4222_1_309 (ec27162_4222_1_741 A))) (ec27162_4222_1_1896 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1903 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_740 A) ec27162_4222_1_341 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_740 A) (Nat.add ec27162_4222_1_484 ec27162_4222_1_341) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_740 A) ec27162_4222_1_484 ec27162_4222_1_341 Bool.true Bool.true (ec27162_4222_1_1902 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1904 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_740 A) (Nat.add ec27162_4222_1_484 ec27162_4222_1_341) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1903 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_740 A) ec27162_4222_1_194 Bool.true (nat_lit 5608) (ec27162_4222_1_748 A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_740 A)) (ec27162_4222_1_1259 A) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec27162_4222_1_1910 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE ec27162_4222_1_102 (ec27162_4222_1_435 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) (Nat.add ec27162_4222_1_484 ec27162_4222_1_341) ec27162_4222_1_102 (ec27162_4222_1_435 A) ec27162_4222_1_148 (ec27162_4222_1_104 ec27162_4222_1_0) (ec27162_4222_1_1259 A) (ec27162_4222_1_743 A ec27162_4222_1_0 (ec27162_4222_1_435 A) ec27162_4222_1_309 (ec27162_4222_1_741 A)) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27162_4222_1_1904 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1911 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)).1 (ec27162_4222_1_1910 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1954 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (Nat.add (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1002) ec27162_4222_1_881)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1885 A D κ H c B S (ec27162_4222_1_1544 A D κ H c B S (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_1002 (nat_lit 8) (ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_604 (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1523 A D κ H c B S) (ec27162_4222_1_1592 A D κ H c B S)))

omit g in
theorem ec27162_4222_1_1955 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (Nat.add (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) (Nat.mul (Nat.succ (nat_lit 1228799)) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1002) ec27162_4222_1_881)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1954 A D κ H c B S (nat_lit 1228799)

omit g in
theorem ec27162_4222_1_1956 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1955 A D κ H c B S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_1957 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (Nat.add ec27162_4222_1_1501 ec27162_4222_1_1529) Bool.true → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1956 A D κ H c B S Bool.true

omit g in
theorem ec27162_4222_1_2002 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_918 ec27162_4222_1_903) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1831 A D κ H c B S (ec27162_4222_1_1837 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2003 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_918 ec27162_4222_1_903) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2002 A D κ H c B S (ec27162_4222_1_62 A)

omit g in
theorem ec27162_4222_1_2011 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 429496729599)) ec27162_4222_1_1189) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1189 Bool.false (nat_lit 429496729599) (ec27162_4222_1_2003 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2037 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_1363 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_872 ec27162_4222_1_881) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1879 A D κ H c B S (ec27162_4222_1_1861 A D κ H c B S)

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

@[reducible] noncomputable def ec74239_1292_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_65

@[reducible] noncomputable def ec74239_1292_1_177 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec74239_1292_1_39 ec74239_1292_1_116 (ec74239_1292_1_144 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


