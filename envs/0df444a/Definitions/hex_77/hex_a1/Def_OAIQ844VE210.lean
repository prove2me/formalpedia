-- Prove2me | Definitions.hex_77.hex_a1.Def_OAIQ844VE210
-- name    : OAIQ844VE210
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:41:41.098103+00:00
-- url     : https://prove2.me/theorems/77a16b32-78c2-5aee-a7ce-f7bf7fb8509c
-- title:
--   Definitions bundle OAIQ844VE210 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 105 declarations of OpenAI's Lean: 56 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_22`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1296`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1350`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1365`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1381`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1395`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1401`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1403`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1408`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1461`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1464`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1466`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1472`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1509`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_390`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_392`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_466`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_535`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_625`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_641`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_643` and 16 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE191`, `OAIQ844VE193`, `OAIQ844VE194`, `OAIQ844VE195`, `OAIQ844VE196` and `OAIQ844VE197` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE219`, `OAIQ844VE220`, `OAIQ844VE221`, `OAIQ844VE223` and `OAIQ844VE224`.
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
import Mathlib.Algebra.MvPolynomial.Division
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
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_3e.hex_b0.Def_OAIQ844VE191
import Definitions.hex_0a.hex_2a.Def_OAIQ844VE193
import Definitions.hex_de.hex_5d.Def_OAIQ844VE194
import Definitions.hex_2f.hex_ef.Def_OAIQ844VE195
import Definitions.hex_2b.hex_0d.Def_OAIQ844VE196
import Definitions.hex_75.hex_ea.Def_OAIQ844VE197

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_3569_1_1

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_4222_1_1739 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_111 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_22) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_22 (ec27162_4222_1_111 A) ec27162_4222_1_303 (ec27162_4222_1_1723 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2068 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_720) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_720 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1556 A D κ H c B S)) (ec27162_4222_1_2055 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2069 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_720) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2068 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_4222_1_2077 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1980704062395439836202684907519)) ec27162_4222_1_762) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_762 Bool.true (nat_lit 1980704062395439836202684907519) (ec27162_4222_1_2069 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2125 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_972 ec27162_4222_1_746) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1867 A D κ H c B S (ec27162_4222_1_2063 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2145 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_141 A) (ec27162_4222_1_335 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1015 ec27162_4222_1_1149) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1828 A D κ H c B S (ec27162_4222_1_2125 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2146 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1015 ec27162_4222_1_1149) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2145 A D κ H c B S (ec27162_4222_1_391 A)

omit g in
theorem ec27162_4222_1_2148 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1283) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1283 Bool.true (nat_lit 24) (ec27162_4222_1_2146 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2152 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_505 ec27162_4222_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_823 ec27162_4222_1_763) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2041 A D κ H c B S (ec27162_4222_1_2062 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2153 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_823 ec27162_4222_1_763) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2152 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_4222_1_2155 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1073741823)) ec27162_4222_1_1112) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1112 Bool.true (nat_lit 1073741823) (ec27162_4222_1_2153 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2156 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1117 ec27162_4222_1_1172) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1117 ec27162_4222_1_1172 Bool.true Bool.false (ec27162_4222_1_2155 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2168 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1147 ec27162_4222_1_795) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2135 A D κ H c B S (ec27162_4222_1_2077 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2170 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1315 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1246 ec27162_4222_1_1315) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1246 ec27162_4222_1_1315 Bool.true Bool.true (ec27162_4222_1_2168 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2171 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1156 ec27162_4222_1_1288) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2128 A D κ H c B K S g (ec27162_4222_1_2148 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2173 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1117 ec27162_4222_1_1172) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2156 A D κ H c B S (ec27162_4222_1_2119 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2199 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1246 ec27162_4222_1_1315) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2170 A D κ H c B S (ec27162_4222_1_2173 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2200 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1494 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1404 ec27162_4222_1_1494) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1404 ec27162_4222_1_1494 Bool.true Bool.true (ec27162_4222_1_2199 A D κ H c B S)

end Setup

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_390 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_372

omit g in
@[reducible] noncomputable def ec27162_7006_1_392 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372

omit g in
@[reducible] noncomputable def ec27162_7006_1_466 :
    Nat :=
  ec27162_7006_1_392 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_535 :
    Nat :=
  ec27162_7006_1_390 ec27162_7006_1_11

omit g in
@[reducible] noncomputable def ec27162_7006_1_625 :
    Nat :=
  Nat.add ec27162_7006_1_535 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_641 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609

omit g in
@[reducible] noncomputable def ec27162_7006_1_643 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_609

omit g in
@[reducible] noncomputable def ec27162_7006_1_682 :
    Nat :=
  ec27162_7006_1_643 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_684 :
    Nat :=
  ec27162_7006_1_58 ec27162_7006_1_625

omit g in
@[reducible] noncomputable def ec27162_7006_1_692 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_7006_1_682

omit g in
@[reducible] noncomputable def ec27162_7006_1_699 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_20

omit g in
@[reducible] noncomputable def ec27162_7006_1_736 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_134

omit g in
@[reducible] noncomputable def ec27162_7006_1_775 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_237

omit g in
@[reducible] noncomputable def ec27162_7006_1_798 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_362

omit g in
@[reducible] noncomputable def ec27162_7006_1_804 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_362

omit g in
@[reducible] noncomputable def ec27162_7006_1_826 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_471

omit g in
@[reducible] noncomputable def ec27162_7006_1_828 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_471

omit g in
@[reducible] noncomputable def ec27162_7006_1_965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_934

omit g in
@[reducible] noncomputable def ec27162_7006_1_984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_965

omit g in
theorem ec27162_7006_1_997 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_227 (ec27162_7006_1_925 A D κ H c S)

omit g in
theorem ec27162_7006_1_1000 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_213 (ec27162_7006_1_925 A D κ H c S)

omit g in
theorem ec27162_7006_1_1004 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_228 (ec27162_7006_1_925 A D κ H c S)

omit g in
theorem ec27162_7006_1_1038 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_287 (ec27162_7006_1_702 A D κ H c S) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_702 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_393 (ec27162_7006_1_702 A D κ H c S) ec27162_7006_1_513

omit g in
@[reducible] noncomputable def ec27162_7006_1_1087 :
    Nat :=
  Nat.add ec27162_7006_1_692 ec27162_7006_1_804

omit g in
@[reducible] noncomputable def ec27162_7006_1_1101 :
    Nat :=
  Nat.add ec27162_7006_1_798 ec27162_7006_1_736

omit g in
@[reducible] noncomputable def ec27162_7006_1_1103 :
    Nat :=
  Nat.add ec27162_7006_1_826 ec27162_7006_1_699

omit g in
@[reducible] noncomputable def ec27162_7006_1_1120 :
    Nat :=
  ec27162_7006_1_69 ec27162_7006_1_1087

omit g in
@[reducible] noncomputable def ec27162_7006_1_1146 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_1103

omit g in
@[reducible] noncomputable def ec27162_7006_1_1147 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_1101

omit g in
@[reducible] noncomputable def ec27162_7006_1_1162 :
    Nat :=
  Nat.add ec27162_7006_1_775 ec27162_7006_1_828

omit g in
theorem ec27162_7006_1_1242 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_382 (ec27162_7006_1_1115 A D κ H c S)

omit g in
theorem ec27162_7006_1_1245 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_377 (ec27162_7006_1_1115 A D κ H c S)

omit g in
theorem ec27162_7006_1_1252 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) d t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_330 (ec27162_7006_1_1115 A D κ H c S)

omit g in
theorem ec27162_7006_1_1255 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_302 (ec27162_7006_1_1115 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126

omit g in
@[reducible] noncomputable def ec27162_7006_1_1261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119

omit g in
theorem ec27162_7006_1_1273 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1249 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1249 A D κ H c S)

omit g in
theorem ec27162_7006_1_1274 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1249 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1249 A D κ H c S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1249 A D κ H c S)

omit g in
theorem ec27162_7006_1_1281 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1249 A D κ H c S)

omit g in
theorem ec27162_7006_1_1292 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172

omit g in
theorem ec27162_7006_1_1293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 ec27162_7006_1_142 ec27162_7006_1_1172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172

omit g in
@[reducible] noncomputable def ec27162_7006_1_1296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172

omit g in
theorem ec27162_7006_1_1297 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172

omit g in
@[reducible] noncomputable def ec27162_7006_1_1303 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec27162_7006_1_430 (ec27162_7006_1_1134 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1336 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec27162_7006_1_214 (ec27162_7006_1_1241 B K)

omit g in
theorem ec27162_7006_1_1337 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_108 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_235 (ec27162_7006_1_1241 B K)

omit g in
theorem ec27162_7006_1_1338 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_108 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_248 (ec27162_7006_1_1241 B K)

omit g in
theorem ec27162_7006_1_1339 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K) ec27162_7006_1_108 (ec27162_7006_1_1259 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_244 (ec27162_7006_1_1259 B K)

omit g in
theorem ec27162_7006_1_1340 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_108 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_235 (ec27162_7006_1_1259 B K)

omit g in
theorem ec27162_7006_1_1341 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K) ec27162_7006_1_108 (ec27162_7006_1_1241 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_244 (ec27162_7006_1_1241 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1342 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec27162_7006_1_214 (ec27162_7006_1_1259 B K)

omit g in
theorem ec27162_7006_1_1343 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_108 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_248 (ec27162_7006_1_1259 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1345 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_146) :=
  fun (B : Real) ↦ ec27162_7006_1_209 ec27162_7006_1_980 (ec27162_7006_1_704 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1347 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117) :=
  fun (H K : Real) ↦ ec27162_7006_1_199 (ec27162_7006_1_515 H K) (ec27162_7006_1_1091 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_146) :=
  ec27162_7006_1_209 ec27162_7006_1_103 ec27162_7006_1_1193

omit g in
@[reducible] noncomputable def ec27162_7006_1_1350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_234) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_234 ec27162_7006_1_740 ec27162_7006_1_940

omit g in
@[reducible] noncomputable def ec27162_7006_1_1365 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1375 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_239) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_239 (ec27162_7006_1_313 B K) ec27162_7006_1_1173

omit g in
@[reducible] noncomputable def ec27162_7006_1_1379 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_198) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_198 ec27162_7006_1_740 (ec27162_7006_1_1026 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1381 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_119) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_119 (ec27162_7006_1_504 A H) (ec27162_7006_1_1175 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1395 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec27162_7006_1_316 (ec27162_7006_1_1345 B)

omit g in
theorem ec27162_7006_1_1399 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) ec27162_7006_1_621 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_621 l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1281 A D κ H c S ec27162_7006_1_621

omit g in
@[reducible] noncomputable def ec27162_7006_1_1401 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_7006_1_365 (ec27162_7006_1_1347 H K)

omit g in
theorem ec27162_7006_1_1402 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) d t :=
  fun (H K : Real) ↦ ec27162_7006_1_330 (ec27162_7006_1_1347 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_7006_1_316 ec27162_7006_1_1348

omit g in
theorem ec27162_7006_1_1405 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  fun (H K : Real) ↦ ec27162_7006_1_377 (ec27162_7006_1_1347 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1408 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 67921920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) ec27162_7006_1_133) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 67921920) ec27162_7006_1_133 (ec27162_7006_1_1017 B K) (ec27162_7006_1_819 B K)

omit g in
theorem ec27162_7006_1_1409 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_382 (ec27162_7006_1_1347 H K)

omit g in
theorem ec27162_7006_1_1411 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 d) :=
  fun (H K : Real) ↦ ec27162_7006_1_302 (ec27162_7006_1_1347 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_334) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_334 ec27162_7006_1_77 ec27162_7006_1_1317

omit g in
@[reducible] noncomputable def ec27162_7006_1_1444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_336) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_336 ec27162_7006_1_97 ec27162_7006_1_1350

omit g in
@[reducible] noncomputable def ec27162_7006_1_1461 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_134) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) ec27162_7006_1_134 (ec27162_7006_1_1008 H K) ec27162_7006_1_960

omit g in
@[reducible] noncomputable def ec27162_7006_1_1464 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec27162_7006_1_1446 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

omit g in
@[reducible] noncomputable def ec27162_7006_1_1466 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) (nat_lit 1)) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) (nat_lit 1) (ec27162_7006_1_1445 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60))

omit g in
@[reducible] noncomputable def ec27162_7006_1_1472 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 67921920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) ec27162_7006_1_204) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 67921920) ec27162_7006_1_204 ec27162_7006_1_85 (ec27162_7006_1_1408 B K)

omit g in
theorem ec27162_7006_1_1501 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1342 B K) ec27162_7006_1_431 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1342 B K) ec27162_7006_1_706 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1342 B K) (Nat.add ec27162_7006_1_431 ec27162_7006_1_706) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1342 B K) ec27162_7006_1_431 ec27162_7006_1_706 Bool.true Bool.false

omit g in
@[reducible] noncomputable def ec27162_7006_1_1509 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 67921920) ec27162_7006_1_326 (ec27162_7006_1_1472 B K)

omit g in
theorem ec27162_7006_1_1740 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 ec27162_7006_1_37 ec27162_7006_1_429 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec27162_7006_1_142 ec27162_7006_1_1172 ec27162_7006_1_37 ec27162_7006_1_951 ec27162_7006_1_429 ec27162_7006_1_1293

omit g in
theorem ec27162_7006_1_1775 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K) ec27162_7006_1_53 (ec27162_7006_1_1058 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_231 (ec27162_7006_1_1259 B K) ec27162_7006_1_53 (ec27162_7006_1_313 B K) (ec27162_7006_1_1058 B K) (ec27162_7006_1_1339 B K)

omit g in
theorem ec27162_7006_1_1776 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1241 B K) ec27162_7006_1_53 (ec27162_7006_1_598 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_231 (ec27162_7006_1_1241 B K) ec27162_7006_1_53 (ec27162_7006_1_979 B K) (ec27162_7006_1_598 B K) (ec27162_7006_1_1341 B K)

omit g in
theorem ec27162_7006_1_1816 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) ec27162_7006_1_117 (ec27162_7006_1_1091 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1402 H K ec27162_7006_1_117 (ec27162_7006_1_515 H K) (ec27162_7006_1_1091 H K) (ec27162_7006_1_1409 H K)

omit g in
theorem ec27162_7006_1_1918 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_313 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1342 B K) (Nat.add (nat_lit 0) ec27162_7006_1_324) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1342 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_313 B K) (nat_lit 0) ec27162_7006_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1342 B K)) (ec27162_7006_1_1343 B K ec27162_7006_1_53 (ec27162_7006_1_313 B K) (ec27162_7006_1_1058 B K) (ec27162_7006_1_1339 B K))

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

@[reducible] noncomputable def ec74239_1292_1_133 :
    Nat :=
  Nat.add ec74239_1292_1_86 ec74239_1292_1_80

@[reducible] noncomputable def ec74239_1292_1_138 :
    Nat :=
  Nat.add ec74239_1292_1_78 ec74239_1292_1_102

@[reducible] noncomputable def ec74239_1292_1_146 :
    Nat :=
  Nat.add ec74239_1292_1_99 ec74239_1292_1_115

@[reducible] noncomputable def ec74239_1292_1_158 :
    Nat :=
  Nat.add ec74239_1292_1_134 ec74239_1292_1_105

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


