-- Prove2me | Definitions.hex_40.hex_2d.Def_OAIQ844VE472
-- name    : OAIQ844VE472
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:28:47.776161+00:00
-- url     : https://prove2.me/theorems/402debd7-4a7b-5576-ae79-245fdd6c1d5a
-- title:
--   Definitions bundle OAIQ844VE472 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 64 declarations of OpenAI's Lean: 16 definitions and 48 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_453`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_684`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_694`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_852`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_896`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_972`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_384`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_630`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_645`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_668`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_670`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_675`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_676`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_76`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_85`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE449`, `OAIQ844VE461`, `OAIQ844VE462`, `OAIQ844VE463` and `OAIQ844VE464` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE479`, `OAIQ844VE480`, `OAIQ844VE481` and `OAIQ844VE482`.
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
import Definitions.hex_59.hex_eb.Def_OAIQ844VE449
import Definitions.hex_80.hex_c8.Def_OAIQ844VE461
import Definitions.hex_fa.hex_45.Def_OAIQ844VE462
import Definitions.hex_8d.hex_ef.Def_OAIQ844VE463
import Definitions.hex_22.hex_c9.Def_OAIQ844VE464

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

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_453 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_10641_1_425

omit g in
@[reducible] noncomputable def ec27162_10641_1_684 :
    Nat :=
  Nat.add ec27162_10641_1_453 ec27162_10641_1_487

omit g in
@[reducible] noncomputable def ec27162_10641_1_694 :
    Nat :=
  ec27162_10641_1_23 ec27162_10641_1_684

omit g in
@[reducible] noncomputable def ec27162_10641_1_852 :
    Nat :=
  Nat.add ec27162_10641_1_694 ec27162_10641_1_739

omit g in
@[reducible] noncomputable def ec27162_10641_1_896 :
    Nat :=
  Nat.add ec27162_10641_1_698 ec27162_10641_1_852

omit g in
@[reducible] noncomputable def ec27162_10641_1_972 :
    Nat :=
  Nat.add ec27162_10641_1_807 ec27162_10641_1_896

omit g in
theorem ec27162_10641_1_1102 :
    ∀ (B K J : Real), @LT.lt.{0} Real Real.instLT ec27162_10641_1_370 ec27162_10641_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_492 ec27162_10641_1_444) Bool.true :=
  fun (B K J : Real) ↦ ec27162_10641_1_961 B K J ec27162_10641_1_370 ec27162_10641_1_130 ec27162_10641_1_492 ec27162_10641_1_444 (ec27162_10641_1_954 B K J ec27162_10641_1_347 ec27162_10641_1_473 (nat_lit 100) (ec27162_10641_1_943 B K J ec27162_10641_1_103 ec27162_10641_1_347 (ec27162_10641_1_532 B J) (ec27162_10641_1_1067 B K J))) (ec27162_10641_1_976 B K J (nat_lit 70) (ec27162_10641_1_1081 B K J))

omit g in
theorem ec27162_10641_1_1103 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_492 ec27162_10641_1_444) Bool.true :=
  fun (B K J : Real) ↦ ec27162_10641_1_1102 B K J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_10641_1_1106 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) ec27162_10641_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_694 ec27162_10641_1_739) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_694 ec27162_10641_1_739 Bool.false Bool.false (ec27162_10641_1_951 B K J ec27162_10641_1_684 Bool.false (nat_lit 3276774) (ec27162_10641_1_957 B K J ec27162_10641_1_141 ec27162_10641_1_522 ec27162_10641_1_453 ec27162_10641_1_487 (ec27162_10641_1_954 B K J ec27162_10641_1_81 ec27162_10641_1_425 (nat_lit 10000000000) (ec27162_10641_1_943 B K J ec27162_10641_1_35 ec27162_10641_1_81 (ec27162_10641_1_127 B) (ec27162_10641_1_1075 B K J))) (ec27162_10641_1_945 B K J ec27162_10641_1_157 ec27162_10641_1_522 (ec27162_10641_1_700 B J) (ec27162_10641_1_1063 B K J)) ec27162_10641_1_717))

omit g in
theorem ec27162_10641_1_1112 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_10641_1_347)) (Nat.mul (nat_lit 100) ec27162_10641_1_533) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_998 B K J L ec27162_10641_1_347 ec27162_10641_1_533 (nat_lit 100) (ec27162_10641_1_987 B K J L ec27162_10641_1_60 ec27162_10641_1_347 (ec27162_10641_1_422 B J) (ec27162_10641_1_1098 B K J L))

omit g in
theorem ec27162_10641_1_1116 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.mul (Nat.succ (nat_lit 32767)) ec27162_10641_1_685) Bool.true :=
  fun (B K J : Real) ↦ ec27162_10641_1_951 B K J ec27162_10641_1_685 Bool.true (nat_lit 32767) (ec27162_10641_1_1103 B K J)

omit g in
theorem ec27162_10641_1_1119 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_10641_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_468 (nat_lit 1)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_987 B K J L (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32767000055705500)) (ec27162_10641_1_1109 B K J L)

omit g in
theorem ec27162_10641_1_1120 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_587 B K) (Nat.add ec27162_10641_1_223 ec27162_10641_1_506) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec27162_10641_1_595 B K ec27162_10641_1_223 ec27162_10641_1_506 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_587 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_12 B) (nat_lit 0) ec27162_10641_1_150 (ec27162_10641_1_605 B K) (ec27162_10641_1_593 B K (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_10641_1_874 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_546 (ec27162_10641_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_41 ec27162_10641_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 (Nat.add ec27162_10641_1_302 ec27162_10641_1_644) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_41 (nat_lit 0) (ec27162_10641_1_133 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_10641_1_548) (ec27162_10641_1_545 (nat_lit 1) ec27162_10641_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec27162_10641_1_860) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_10641_1_559 ec27162_10641_1_302 ec27162_10641_1_644 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_10641_1_548 ec27162_10641_1_258 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_548 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_39 (nat_lit 0) ec27162_10641_1_208 ec27162_10641_1_550 (ec27162_10641_1_543 ec27162_10641_1_25 ec27162_10641_1_39 ec27162_10641_1_165 ec27162_10641_1_803) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_347 ec27162_10641_1_39 ec27162_10641_1_1033 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_10641_1_39 ec27162_10641_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))) (ec27162_10641_1_559 ec27162_10641_1_292 ec27162_10641_1_526 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_10641_1_548 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_48 (nat_lit 0) ec27162_10641_1_251 ec27162_10641_1_550 (ec27162_10641_1_543 ec27162_10641_1_72 ec27162_10641_1_48 ec27162_10641_1_322 ec27162_10641_1_542) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323 (Nat.add ec27162_10641_1_276 ec27162_10641_1_342) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_48 (nat_lit 0) (ec27162_10641_1_93 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_10641_1_394) (ec27162_10641_1_395 (nat_lit 1) ec27162_10641_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec27162_10641_1_696) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_10641_1_394 ec27162_10641_1_276 ec27162_10641_1_342 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_10641_1_394 ec27162_10641_1_216 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_394 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_46 (nat_lit 0) ec27162_10641_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_10641_1_394) (ec27162_10641_1_396 ec27162_10641_1_28 ec27162_10641_1_46 ec27162_10641_1_156 ec27162_10641_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 (Nat.add ec27162_10641_1_236 ec27162_10641_1_354) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_46 (nat_lit 0) (ec27162_10641_1_92 ec27162_10641_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_10641_1_577) (ec27162_10641_1_575 ec27162_10641_1_8 ec27162_10641_1_46 ec27162_10641_1_408 ec27162_10641_1_576) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_10641_1_577 ec27162_10641_1_236 ec27162_10641_1_354 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_10641_1_577 ec27162_10641_1_163 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_577 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_347 (nat_lit 0) ec27162_10641_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_10641_1_577) (ec27162_10641_1_574 (nat_lit 1) ec27162_10641_1_347 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec27162_10641_1_820) ec27162_10641_1_1033)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_10641_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_10641_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_10641_1_46) ec27162_10641_1_154 ec27162_10641_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_577 ec27162_10641_1_347 ec27162_10641_1_116 (nat_lit 594) (ec27162_10641_1_575 (nat_lit 1) ec27162_10641_1_347 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec27162_10641_1_820)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_10641_1_577 ec27162_10641_1_46 ec27162_10641_1_147 (nat_lit 256) (ec27162_10641_1_574 ec27162_10641_1_8 ec27162_10641_1_46 ec27162_10641_1_408 ec27162_10641_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_10641_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_10641_1_46) ec27162_10641_1_48 ec27162_10641_1_220 ec27162_10641_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_394 ec27162_10641_1_46 ec27162_10641_1_168 (nat_lit 10) (ec27162_10641_1_395 ec27162_10641_1_28 ec27162_10641_1_46 ec27162_10641_1_156 ec27162_10641_1_387)) (ec27162_10641_1_396 (nat_lit 1) ec27162_10641_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec27162_10641_1_696) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_10641_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_10641_1_91 ec27162_10641_1_48) ec27162_10641_1_41 ec27162_10641_1_420 ec27162_10641_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27162_10641_1_548 ec27162_10641_1_91 ec27162_10641_1_48 ec27162_10641_1_262 ec27162_10641_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_548 ec27162_10641_1_39 ec27162_10641_1_211 (nat_lit 10) (ec27162_10641_1_545 ec27162_10641_1_25 ec27162_10641_1_39 ec27162_10641_1_165 ec27162_10641_1_803)) (ec27162_10641_1_545 ec27162_10641_1_72 ec27162_10641_1_48 ec27162_10641_1_322 ec27162_10641_1_542)) (ec27162_10641_1_543 (nat_lit 1) ec27162_10641_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec27162_10641_1_860) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_10641_1_546 ec27162_10641_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec27162_10641_1_522 Bool.false (nat_lit 10000000000) (nat_lit 1) ec27162_10641_1_454))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27162_10641_1_522 B (ec27162_10641_1_76 H B K h) ec27162_10641_1_1041)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_587 B K) (ec27162_10641_1_100 B K) (ec27162_10641_1_229 B K) ec27162_10641_1_359 ec27162_10641_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_10641_1_587 B K) (ec27162_10641_1_38 K) (ec27162_10641_1_12 B) ec27162_10641_1_250 ec27162_10641_1_162 (ec27162_10641_1_591 B K ec27162_10641_1_63 (ec27162_10641_1_38 K) (ec27162_10641_1_376 B K) (ec27162_10641_1_590 B K)) (ec27162_10641_1_591 B K (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_10641_1_874 B K))) (ec27162_10641_1_593 B K ec27162_10641_1_29 (ec27162_10641_1_229 B K) (ec27162_10641_1_131 B) (ec27162_10641_1_825 B K)) (ec27162_10641_1_1046 H B K h))

omit g in
theorem ec27162_10641_1_1122 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) ec27162_10641_1_130 ec27162_10641_1_517 → @LT.lt.{0} Real Real.instLT ec27162_10641_1_370 ec27162_10641_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_549 ec27162_10641_1_517) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_990 B K J L ec27162_10641_1_370 ec27162_10641_1_130 ec27162_10641_1_549 ec27162_10641_1_517 (ec27162_10641_1_1112 B K J L)

omit g in
theorem ec27162_10641_1_1125 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) ec27162_10641_1_852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_698 ec27162_10641_1_852) (Bool.or Bool.true Bool.false) :=
  fun (B K J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_698 ec27162_10641_1_852 Bool.true Bool.false (ec27162_10641_1_1116 B K J)

omit g in
theorem ec27162_10641_1_1128 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_10641_1_81)) (Nat.mul (nat_lit 10000000000) ec27162_10641_1_493) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_998 B K J L ec27162_10641_1_81 ec27162_10641_1_493 (nat_lit 10000000000) (ec27162_10641_1_1119 B K J L)

omit g in
theorem ec27162_10641_1_1135 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) ec27162_10641_1_522 ec27162_10641_1_572 → @Eq.{1} Real ec27162_10641_1_522 ec27162_10641_1_141 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_507 ec27162_10641_1_572) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_994 B K J L ec27162_10641_1_141 ec27162_10641_1_522 ec27162_10641_1_507 ec27162_10641_1_572 (ec27162_10641_1_1128 B K J L)

omit g in
theorem ec27162_10641_1_1141 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_587 B K) (Nat.add ec27162_10641_1_293 ec27162_10641_1_628) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec27162_10641_1_595 B K ec27162_10641_1_293 ec27162_10641_1_628 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_587 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_38 K) (nat_lit 0) ec27162_10641_1_268 (ec27162_10641_1_605 B K) (ec27162_10641_1_593 B K ec27162_10641_1_63 (ec27162_10641_1_38 K) (ec27162_10641_1_376 B K) (ec27162_10641_1_590 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_42 B) (ec27162_10641_1_38 K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_10641_1_42 B) (ec27162_10641_1_1042 H B K h) (ec27162_10641_1_143 B)) (ec27162_10641_1_242 H B K h))) (ec27162_10641_1_1120 H B K h)

omit g in
theorem ec27162_10641_1_1145 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_229 B K) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) (Nat.add ec27162_10641_1_293 ec27162_10641_1_628) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_229 B K) (nat_lit 0) (ec27162_10641_1_128 ec27162_10641_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_10641_1_587 B K)) (ec27162_10641_1_591 B K ec27162_10641_1_29 (ec27162_10641_1_229 B K) (ec27162_10641_1_131 B) (ec27162_10641_1_825 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_10641_1_1141 H B K h)

omit g in
theorem ec27162_10641_1_1146 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_229 B K) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_229 B K) (ec27162_10641_1_1145 H B K h)

omit g in
theorem ec27162_10641_1_1147 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (L : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_151 B K)) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (L : Nat) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec27162_10641_1_49 L) (ec27162_10641_1_151 B K) hL (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).1 (ec27162_10641_1_1146 H B K h)

omit g in
theorem ec27162_10641_1_1154 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_440 ec27162_10641_1_699) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_1139 B K J (ec27162_10641_1_1045 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1156 :
    ∀ (B K J : Real) (L : Nat), @LE.le.{0} Real Real.instLE (ec27162_10641_1_89 L) (ec27162_10641_1_229 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_584 ec27162_10641_1_636) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_993 B K J L (ec27162_10641_1_89 L) (ec27162_10641_1_229 B K) ec27162_10641_1_584 ec27162_10641_1_636 (ec27162_10641_1_987 B K J L ec27162_10641_1_219 (ec27162_10641_1_89 L) (ec27162_10641_1_844 B J L) (ec27162_10641_1_1091 B K J L)) (ec27162_10641_1_989 B K J L ec27162_10641_1_327 (ec27162_10641_1_229 B K) (ec27162_10641_1_903 B J L) (ec27162_10641_1_1078 B K J L))

omit g in
theorem ec27162_10641_1_1157 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_42 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_611 ec27162_10641_1_633) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_994 B K J L B (ec27162_10641_1_42 B) ec27162_10641_1_611 ec27162_10641_1_633 (ec27162_10641_1_987 B K J L ec27162_10641_1_252 B (ec27162_10641_1_857 B J L) (ec27162_10641_1_1088 B K J L)) (ec27162_10641_1_989 B K J L ec27162_10641_1_304 (ec27162_10641_1_42 B) (ec27162_10641_1_880 B J L) (ec27162_10641_1_1084 B K J L))

omit g in
theorem ec27162_10641_1_1158 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_611 ec27162_10641_1_633) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1157 B K J L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2

omit g in
theorem ec27162_10641_1_1163 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_10641_1_785) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_951 B K J ec27162_10641_1_785 Bool.false (nat_lit 1638399) (ec27162_10641_1_1154 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1164 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819199)) ec27162_10641_1_778) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_778 Bool.false (nat_lit 819199) (ec27162_10641_1_1158 B K J L)

omit g in
theorem ec27162_10641_1_1168 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) ec27162_10641_1_896 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_807 ec27162_10641_1_896) (Bool.or Bool.true Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_807 ec27162_10641_1_896 Bool.true Bool.true (ec27162_10641_1_1159 H B K h J)

omit g in
theorem ec27162_10641_1_1172 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) ec27162_10641_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_791 ec27162_10641_1_904) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_791 ec27162_10641_1_904 Bool.false Bool.false (ec27162_10641_1_1163 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1180 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_824 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_787 ec27162_10641_1_824) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_787 ec27162_10641_1_824 Bool.false Bool.false (ec27162_10641_1_1164 B K J L)

omit g in
theorem ec27162_10641_1_1184 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_694 ec27162_10641_1_739) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) ↦ ec27162_10641_1_1106 B K J (ec27162_10641_1_951 B K J ec27162_10641_1_729 Bool.false (nat_lit 3276799) (ec27162_10641_1_957 B K J B (ec27162_10641_1_42 B) ec27162_10641_1_520 ec27162_10641_1_582 (ec27162_10641_1_943 B K J ec27162_10641_1_224 B (ec27162_10641_1_817 B J) (ec27162_10641_1_1060 B K J)) (ec27162_10641_1_945 B K J ec27162_10641_1_328 (ec27162_10641_1_42 B) (ec27162_10641_1_908 B K J) (ec27162_10641_1_1027 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2))

omit g in
theorem ec27162_10641_1_1192 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_418 ec27162_10641_1_692) Bool.true :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_1165 B K J (ec27162_10641_1_1043 H B K h)

omit g in
theorem ec27162_10641_1_1197 :
    ∀ (B K J : Real) (L : Nat), @LE.le.{0} Real Real.instLE ec27162_10641_1_522 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_568 ec27162_10641_1_609) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_993 B K J L ec27162_10641_1_522 B ec27162_10641_1_568 ec27162_10641_1_609 (ec27162_10641_1_987 B K J L ec27162_10641_1_155 ec27162_10641_1_522 (ec27162_10641_1_755 B J L) (ec27162_10641_1_1094 B K J L)) (ec27162_10641_1_1092 B K J L)

omit g in
theorem ec27162_10641_1_1198 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_568 ec27162_10641_1_609) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_1197 B K J L (ec27162_10641_1_76 H B K h)

omit g in
theorem ec27162_10641_1_1201 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_10641_1_767) Bool.true :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_951 B K J ec27162_10641_1_767 Bool.true (nat_lit 24) (ec27162_10641_1_1192 H B K h J)

omit g in
theorem ec27162_10641_1_1205 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819174)) ec27162_10641_1_752) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_752 Bool.false (nat_lit 819174) (ec27162_10641_1_1198 H B K h J L)

omit g in
theorem ec27162_10641_1_1211 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_732 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_760 ec27162_10641_1_732) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_760 ec27162_10641_1_732 Bool.false Bool.false (ec27162_10641_1_1205 H B K h J L)

omit g in
theorem ec27162_10641_1_1220 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_766 ec27162_10641_1_783) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_766 ec27162_10641_1_783 Bool.false Bool.true (ec27162_10641_1_951 B K J ec27162_10641_1_754 Bool.false (nat_lit 3276799) (ec27162_10641_1_965 B K J (ec27162_10641_1_42 B) (ec27162_10641_1_38 K) ec27162_10641_1_583 ec27162_10641_1_610 (ec27162_10641_1_943 B K J ec27162_10641_1_328 (ec27162_10641_1_42 B) (ec27162_10641_1_908 B K J) (ec27162_10641_1_1027 B K J)) (ec27162_10641_1_945 B K J ec27162_10641_1_351 (ec27162_10641_1_38 K) (ec27162_10641_1_926 B K J) (ec27162_10641_1_940 B K J)) (ec27162_10641_1_242 H B K h))) (ec27162_10641_1_1201 H B K h J)

omit g in
theorem ec27162_10641_1_1221 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real ec27162_10641_1_522 ec27162_10641_1_141 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_507 ec27162_10641_1_572) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1135 B K J L (ec27162_10641_1_989 B K J L ec27162_10641_1_155 ec27162_10641_1_522 (ec27162_10641_1_755 B J L) (ec27162_10641_1_1094 B K J L))

omit g in
theorem ec27162_10641_1_1222 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_507 ec27162_10641_1_572) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1221 B K J L ec27162_10641_1_717

omit g in
theorem ec27162_10641_1_1223 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819174)) ec27162_10641_1_724) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_724 Bool.false (nat_lit 819174) (ec27162_10641_1_1222 B K J L)

omit g in
theorem ec27162_10641_1_1224 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add ec27162_10641_1_335 ec27162_10641_1_349) Bool.true :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_891 B K J ec27162_10641_1_129 (ec27162_10641_1_407 K J) ec27162_10641_1_335 ec27162_10641_1_349 (ec27162_10641_1_890 B K J ec27162_10641_1_81 ec27162_10641_1_305 (nat_lit 18446744073709551616) (ec27162_10641_1_885 B K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910326400)) (ec27162_10641_1_1053 B K J))) (ec27162_10641_1_1049 B K J) (ec27162_10641_1_1196 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1225 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_10641_1_565) Bool.true :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_893 B K J ec27162_10641_1_565 Bool.true (nat_lit 49) (ec27162_10641_1_1224 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1226 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) ec27162_10641_1_716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add ec27162_10641_1_599 ec27162_10641_1_716) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_889 B K J ec27162_10641_1_599 ec27162_10641_1_716 Bool.true Bool.false (ec27162_10641_1_1225 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1233 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_787 ec27162_10641_1_824) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1180 B K J L (ec27162_10641_1_997 B K J L ec27162_10641_1_819 Bool.false (nat_lit 819199) (ec27162_10641_1_994 B K J L (ec27162_10641_1_70 K) (ec27162_10641_1_344 K) ec27162_10641_1_659 ec27162_10641_1_673 (ec27162_10641_1_998 B K J L (ec27162_10641_1_38 K) ec27162_10641_1_648 (nat_lit 2) (ec27162_10641_1_987 B K J L ec27162_10641_1_353 (ec27162_10641_1_38 K) (ec27162_10641_1_928 B K J L) (ec27162_10641_1_1070 B K J L))) (ec27162_10641_1_989 B K J L ec27162_10641_1_426 (ec27162_10641_1_344 K) (ec27162_10641_1_977 B K J L) (ec27162_10641_1_1037 B K J L)) (ec27162_10641_1_240 K)))

omit g in
theorem ec27162_10641_1_1236 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_758 ec27162_10641_1_876) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_758 ec27162_10641_1_876 Bool.false Bool.true (ec27162_10641_1_951 B K J ec27162_10641_1_750 Bool.false (nat_lit 1638399) (ec27162_10641_1_957 B K J (ec27162_10641_1_70 K) (ec27162_10641_1_344 K) ec27162_10641_1_625 ec27162_10641_1_551 (ec27162_10641_1_954 B K J (ec27162_10641_1_38 K) ec27162_10641_1_614 (nat_lit 2) (ec27162_10641_1_943 B K J ec27162_10641_1_351 (ec27162_10641_1_38 K) (ec27162_10641_1_926 B K J) (ec27162_10641_1_940 B K J))) (ec27162_10641_1_945 B K J ec27162_10641_1_285 (ec27162_10641_1_344 K) (ec27162_10641_1_866 B K J) (ec27162_10641_1_1051 B K J)) (ec27162_10641_1_240 K))) (ec27162_10641_1_1220 H B K h J)

omit g in
theorem ec27162_10641_1_1238 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) ec27162_10641_1_973 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_933 ec27162_10641_1_973) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec27162_10641_1_950 B K J ec27162_10641_1_933 ec27162_10641_1_973 Bool.true Bool.false (ec27162_10641_1_1236 H B K h J)

omit g in
theorem ec27162_10641_1_1241 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.add ec27162_10641_1_698 ec27162_10641_1_852) (Bool.or Bool.true Bool.false) :=
  fun (B K J : Real) ↦ ec27162_10641_1_1125 B K J (ec27162_10641_1_1184 B K J)

omit g in
theorem ec27162_10641_1_1243 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_584 ec27162_10641_1_636) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) ↦ ec27162_10641_1_1156 B K J L (ec27162_10641_1_1147 H B K h L hL)

omit g in
theorem ec27162_10641_1_1245 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819199)) ec27162_10641_1_780) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_780 Bool.false (nat_lit 819199) (ec27162_10641_1_1243 H B K h J L hL)

omit g in
theorem ec27162_10641_1_1246 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_822 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_788 ec27162_10641_1_822) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_788 ec27162_10641_1_822 Bool.false Bool.true (ec27162_10641_1_1245 H B K h J L hL)

omit g in
theorem ec27162_10641_1_1256 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_760 ec27162_10641_1_732) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_1211 H B K h J L (ec27162_10641_1_1223 B K J L)

omit g in
theorem ec27162_10641_1_1258 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_867 ec27162_10641_1_900) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_867 ec27162_10641_1_900 Bool.false Bool.false (ec27162_10641_1_1256 H B K h J L)

omit g in
theorem ec27162_10641_1_1267 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_867 ec27162_10641_1_900) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_1258 H B K h J L (ec27162_10641_1_1233 B K J L)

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
@[reducible] noncomputable def ec85815_4452_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_4452_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17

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
@[reducible] noncomputable def ec27420_2864_1_384 :
    Nat :=
  ec27420_2864_1_6 ec27420_2864_1_350

omit hy in
@[reducible] noncomputable def ec27420_2864_1_630 :
    Nat :=
  Nat.add ec27420_2864_1_384 ec27420_2864_1_522

omit hy in
@[reducible] noncomputable def ec27420_2864_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_91 ec27420_2864_1_277 (ec27420_2864_1_572 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_87 (ec27420_2864_1_528 P) (ec27420_2864_1_466 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_670 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_72 ec27420_2864_1_277 (ec27420_2864_1_621 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_675 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec27420_2864_1_43 (ec27420_2864_1_466 P) (ec27420_2864_1_599 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_89 (ec27420_2864_1_293 P) (ec27420_2864_1_634 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


