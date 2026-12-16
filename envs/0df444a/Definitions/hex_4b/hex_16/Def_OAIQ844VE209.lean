-- Prove2me | Definitions.hex_4b.hex_16.Def_OAIQ844VE209
-- name    : OAIQ844VE209
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:42:11.190895+00:00
-- url     : https://prove2.me/theorems/4b160cf4-7405-58ca-a6d3-d78f2a39a0f1
-- title:
--   Definitions bundle OAIQ844VE209 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 59 declarations of OpenAI's Lean: 3 definitions and 56 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_24`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE191`, `OAIQ844VE192`, `OAIQ844VE193`, `OAIQ844VE194` and `OAIQ844VE195` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE223` and `OAIQ844VE225`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_3e.hex_b0.Def_OAIQ844VE191
import Definitions.hex_f9.hex_7b.Def_OAIQ844VE192
import Definitions.hex_0a.hex_2a.Def_OAIQ844VE193
import Definitions.hex_de.hex_5d.Def_OAIQ844VE194
import Definitions.hex_2f.hex_ef.Def_OAIQ844VE195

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
@[reducible] noncomputable def ec73929_3569_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_12 (nat_lit 1)

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27162_4222_1_1552 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_330 (ec27162_4222_1_1132 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_330 ec27162_4222_1_475 (ec27162_4222_1_1132 A D κ H c B S) (ec27162_4222_1_1526 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1575 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S)) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_434 ec27162_4222_1_253) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1368 A D κ H c B S ec27162_4222_1_253 (ec27162_4222_1_11 A) (ec27162_4222_1_1090 A D κ H c B S) (ec27162_4222_1_1552 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1576 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_253 (ec27162_4222_1_1090 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_253 (ec27162_4222_1_11 A) (ec27162_4222_1_1090 A D κ H c B S) (ec27162_4222_1_1552 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1577 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_146 (ec27162_4222_1_1020 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_146 (ec27162_4222_1_30 B) (ec27162_4222_1_1020 A D κ H c S) (ec27162_4222_1_1576 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1580 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_67 (ec27162_4222_1_940 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_67 (ec27162_4222_1_111 A) (ec27162_4222_1_940 A D κ H c S) (ec27162_4222_1_1577 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1583 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_33 (ec27162_4222_1_827 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1371 A D κ H c B S ec27162_4222_1_33 ec27162_4222_1_102 (ec27162_4222_1_827 A D κ H c S) (ec27162_4222_1_1580 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1584 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_434 ec27162_4222_1_33) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1368 A D κ H c B S ec27162_4222_1_33 ec27162_4222_1_102 (ec27162_4222_1_827 A D κ H c S) (ec27162_4222_1_1580 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1644 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) ec27162_4222_1_1176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_1088 ec27162_4222_1_1176) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_1088 ec27162_4222_1_1176 Bool.true Bool.false (ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_908 ec27162_4222_1_544 Bool.true Bool.true (ec27162_4222_1_1373 A D κ H c B S ec27162_4222_1_505 ec27162_4222_1_166 ec27162_4222_1_602 ec27162_4222_1_507 (ec27162_4222_1_1374 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_579 (nat_lit 100) (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_330 ec27162_4222_1_475 (ec27162_4222_1_1132 A D κ H c B S) (ec27162_4222_1_1526 A D κ H c B S))) (ec27162_4222_1_1377 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_485 (nat_lit 70) (ec27162_4222_1_1584 A D κ H c B S)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_501 Bool.true (nat_lit 461168601842738790329) (ec27162_4222_1_1373 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1369 A D κ H c B S)) (ec27162_4222_1_1584 A D κ H c B S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit g in
theorem ec27162_4222_1_1652 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_912 ec27162_4222_1_895) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_912 ec27162_4222_1_895 Bool.false Bool.false (ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_885 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_4222_1_1369 A D κ H c B S) (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_773 A D κ H c S) ec27162_4222_1_639 ec27162_4222_1_452 (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_396 (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_1307 A D κ H c B S) (ec27162_4222_1_1372 A D κ H c B S)) (ec27162_4222_1_1368 A D κ H c B S (nat_lit 1) (ec27162_4222_1_773 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955163200)) (ec27162_4222_1_1583 A D κ H c B S)) (ec27162_4222_1_650 A D κ H c S))) (ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_869 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_1369 A D κ H c B S) (ec27162_4222_1_11 A) (ec27162_4222_1_111 A) ec27162_4222_1_550 ec27162_4222_1_492 (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_253 (ec27162_4222_1_11 A) (ec27162_4222_1_1090 A D κ H c B S) (ec27162_4222_1_1552 A D κ H c B S)) (ec27162_4222_1_1368 A D κ H c B S ec27162_4222_1_67 (ec27162_4222_1_111 A) (ec27162_4222_1_940 A D κ H c S) (ec27162_4222_1_1577 A D κ H c B S)) (ec27162_4222_1_62 A)))

omit g in
theorem ec27162_4222_1_1707 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_503 ec27162_4222_1_565) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1373 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_11 A) ec27162_4222_1_503 ec27162_4222_1_565 (ec27162_4222_1_1374 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_483 (nat_lit 18446744073709551616) (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_33 ec27162_4222_1_102 (ec27162_4222_1_827 A D κ H c S) (ec27162_4222_1_1580 A D κ H c B S))) (ec27162_4222_1_1575 A D κ H c B S) (ec27162_4222_1_1615 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1712 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_11 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 ec27162_4222_1_147) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_147 (ec27162_4222_1_11 A) (ec27162_4222_1_627 A B) (ec27162_4222_1_1696 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1714 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_873) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_873 Bool.true (nat_lit 24) (ec27162_4222_1_1707 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1727 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_111 A) ec27162_4222_1_558 → @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_609 ec27162_4222_1_558) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1514 A D κ H c B S (ec27162_4222_1_11 A) (ec27162_4222_1_111 A) ec27162_4222_1_609 ec27162_4222_1_558 (ec27162_4222_1_1712 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1791 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_532) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1513 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1505 A D κ H c B S)) (ec27162_4222_1_1760 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1792 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_532) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1791 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_4222_1_1809 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 39614081238685424688701636607)) ec27162_4222_1_567) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_567 Bool.true (nat_lit 39614081238685424688701636607) (ec27162_4222_1_1792 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1820 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_877 ec27162_4222_1_893) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_877 ec27162_4222_1_893 Bool.false Bool.true (ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_841 Bool.false (nat_lit 49) (ec27162_4222_1_1375 A D κ H c B S (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) ec27162_4222_1_494 ec27162_4222_1_529 (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_67 (ec27162_4222_1_111 A) (ec27162_4222_1_940 A D κ H c S) (ec27162_4222_1_1577 A D κ H c B S)) (ec27162_4222_1_1368 A D κ H c B S ec27162_4222_1_146 (ec27162_4222_1_30 B) (ec27162_4222_1_1020 A D κ H c S) (ec27162_4222_1_1576 A D κ H c B S)) (ec27162_4222_1_469 A D κ H c B K g))) (ec27162_4222_1_1714 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1823 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) ec27162_4222_1_1262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_1157 ec27162_4222_1_1262) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_1157 ec27162_4222_1_1262 Bool.true Bool.false (ec27162_4222_1_1820 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1832 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1084 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_597 ec27162_4222_1_1084) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_597 ec27162_4222_1_1084 Bool.true Bool.false (ec27162_4222_1_1809 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1842 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_1088 ec27162_4222_1_1176) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1644 A D κ H c B S (ec27162_4222_1_1652 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1848 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_682 ec27162_4222_1_660) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1651 A D κ H c B S (ec27162_4222_1_1656 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1853 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) ec27162_4222_1_1365 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_1308 ec27162_4222_1_1365) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_1308 ec27162_4222_1_1365 Bool.true Bool.true (ec27162_4222_1_1842 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1882 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_811 ec27162_4222_1_1032) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) ec27162_4222_1_811 ec27162_4222_1_1032 (ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_479 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1475 A D κ H c B S) (ec27162_4222_1_1507 A D κ H c B S)) (ec27162_4222_1_1848 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1883 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_811 ec27162_4222_1_1032) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1882 A D κ H c B S (ec27162_4222_1_1354 A D κ H c S)

omit g in
theorem ec27162_4222_1_1892 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_4222_1_1205) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_1205 Bool.false (nat_lit 65535) (ec27162_4222_1_1883 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1893 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_783 ec27162_4222_1_962) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1822 A D κ H c S (ec27162_4222_1_1626 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1901 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1154) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1154 Bool.true (nat_lit 1638399) (ec27162_4222_1_1893 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1905 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_249) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_249 A (ec27162_4222_1_1039 A D κ H c B S) (ec27162_4222_1_1890 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1906 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_249) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_249 A (ec27162_4222_1_1039 A D κ H c B S) (ec27162_4222_1_1890 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1916 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_443 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_123) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_123 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_828 B) (ec27162_4222_1_1907 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1918 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_846 → @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_814 ec27162_4222_1_846) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1543 A D κ H c B S A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_814 ec27162_4222_1_846 (ec27162_4222_1_1905 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1935 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_475) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_82) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_82 ec27162_4222_1_475 (ec27162_4222_1_448 B) (ec27162_4222_1_1915 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1936 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) A ec27162_4222_1_816 → @LE.le.{0} Real Real.instLE (ec27162_4222_1_443 A D κ H c S) A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_774 ec27162_4222_1_816) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1543 A D κ H c B S (ec27162_4222_1_443 A D κ H c S) A ec27162_4222_1_774 ec27162_4222_1_816 (ec27162_4222_1_1916 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1947 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_4222_1_475)) (Nat.mul (nat_lit 100) ec27162_4222_1_756) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1544 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_756 (nat_lit 100) (ec27162_4222_1_1935 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1951 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_166 ec27162_4222_1_714 → @LT.lt.{0} Real Real.instLT ec27162_4222_1_505 ec27162_4222_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_784 ec27162_4222_1_714) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S ec27162_4222_1_505 ec27162_4222_1_166 ec27162_4222_1_784 ec27162_4222_1_714 (ec27162_4222_1_1947 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1993 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_597 ec27162_4222_1_1084) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1832 A D κ H c B S (ec27162_4222_1_1810 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2007 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1174 ec27162_4222_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1174 ec27162_4222_1_1367 Bool.true Bool.false (ec27162_4222_1_1993 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2045 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1202 ec27162_4222_1_1163) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1850 A D κ H c B K S g (ec27162_4222_1_1901 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2049 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1327 ec27162_4222_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1327 ec27162_4222_1_1335 Bool.true Bool.false (ec27162_4222_1_2045 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2072 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_814 ec27162_4222_1_846) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1918 A D κ H c B S (ec27162_4222_1_1875 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2073 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_814 ec27162_4222_1_846) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2072 A D κ H c B S (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)

omit g in
theorem ec27162_4222_1_2078 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1124) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1124 Bool.false (nat_lit 1638399) (ec27162_4222_1_2073 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2080 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1323 ec27162_4222_1_1245) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2001 A D κ H c B S (ec27162_4222_1_1814 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2083 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_443 A D κ H c S) A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_774 ec27162_4222_1_816) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1936 A D κ H c B S (ec27162_4222_1_1906 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2084 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_774 ec27162_4222_1_816) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2083 A D κ H c B S (ec27162_4222_1_149 A D κ H c S)

omit g in
theorem ec27162_4222_1_2087 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1111) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1111 Bool.false (nat_lit 1638399) (ec27162_4222_1_2084 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2092 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_770 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1118 ec27162_4222_1_770) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1118 ec27162_4222_1_770 Bool.false Bool.true (ec27162_4222_1_2087 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2197 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le B (ec27162_4222_1_835 A D κ H c S) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le B (ec27162_4222_1_835 A D κ H c S)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) (Nat.add ec27162_4222_1_1445 ec27162_4222_1_1497) (ec27162_4222_1_2097 A D κ H c B K S g (ec27162_4222_1_1998 A D κ H c S (ec27162_4222_1_2049 A D κ H c B K S g (ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1201 ec27162_4222_1_1182 Bool.false Bool.false (ec27162_4222_1_2183 A D κ H c S ec27162_4222_1_1186 Bool.false (nat_lit 107374182399) (ec27162_4222_1_1757 A D κ H c S ((ec27162_4222_1_722 A D κ H c S).2.2.2.2.2.2.1 ((ec27162_4222_1_690 A D κ H c S).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_4222_1_2186 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_4222_1_2186 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_4222_1_2182 A D κ H c S) ec27162_4222_1_102 (ec27162_4222_1_647 A D κ H c S).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) (Nat.add ec27162_4222_1_455 ec27162_4222_1_343) ec27162_4222_1_102 (ec27162_4222_1_2182 A D κ H c S) ec27162_4222_1_133 (ec27162_4222_1_96 ec27162_4222_1_47) (ec27162_4222_1_2184 A D κ H c S) (ec27162_4222_1_2189 A D κ H c S ec27162_4222_1_47 (ec27162_4222_1_2182 A D κ H c S) ec27162_4222_1_275 (ec27162_4222_1_2188 A D κ H c S)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_2180 A D κ H c S) ec27162_4222_1_455 ec27162_4222_1_343 Bool.true Bool.true (ec27162_4222_1_2181 A D κ H c S ec27162_4222_1_176 (ec27162_4222_1_2182 A D κ H c S) ec27162_4222_1_202 ec27162_4222_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_2180 A D κ H c S) ec27162_4222_1_102 ec27162_4222_1_128 (nat_lit 302231454903657293414400) (ec27162_4222_1_2189 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629173657604)) (ec27162_4222_1_1297 A D κ H c S))) (ec27162_4222_1_990 A D κ H c S ec27162_4222_1_47 (ec27162_4222_1_2182 A D κ H c S) ec27162_4222_1_275 (ec27162_4222_1_2188 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_4222_1_176 (ec27162_4222_1_2190 A D κ H c S) (ec27162_4222_1_2182 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (Nat.add ec27162_4222_1_520 ec27162_4222_1_545) ec27162_4222_1_176 (ec27162_4222_1_2190 A D κ H c S) (Nat.mul (nat_lit 302231454903657293414400) ec27162_4222_1_232) (ec27162_4222_1_181 ec27162_4222_1_3) (ec27162_4222_1_2191 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_232 (nat_lit 302231454903657293414400) (ec27162_4222_1_2195 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630420)) (ec27162_4222_1_1406 A D κ H c B S))) (ec27162_4222_1_2196 A D κ H c B S ec27162_4222_1_3 (ec27162_4222_1_2190 A D κ H c S) ec27162_4222_1_296 (ec27162_4222_1_2193 A D κ H c B S)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1645 A D κ H c B K S g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1063 A D κ H c B S) B (ec27162_4222_1_835 A D κ H c S) ec27162_4222_1_351 ec27162_4222_1_355 (ec27162_4222_1_2196 A D κ H c B S ec27162_4222_1_70 B (ec27162_4222_1_961 A D κ H c S) (ec27162_4222_1_1070 A D κ H c B S)) (ec27162_4222_1_2191 A D κ H c B S (ec27162_4222_1_2190 A D κ H c S) ec27162_4222_1_292 (nat_lit 4) (ec27162_4222_1_2195 A D κ H c B S ec27162_4222_1_3 (ec27162_4222_1_2190 A D κ H c S) ec27162_4222_1_296 (ec27162_4222_1_2193 A D κ H c B S))) h))) (ec27162_4222_1_260 A D κ H c B K S g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_2180 A D κ H c S) ec27162_4222_1_195 Bool.true (nat_lit 302231454903657293414398) (ec27162_4222_1_2181 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_2180 A D κ H c S)) (ec27162_4222_1_2184 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))) (ec27162_4222_1_1624 A D κ H c B K g))))) (ec27162_4222_1_2183 A D κ H c S ec27162_4222_1_1168 Bool.false (nat_lit 107374182399) (ec27162_4222_1_1785 A D κ H c S (ec27162_4222_1_117 (ec27162_4222_1_11 A) (ec27162_4222_1_2187 A D κ H c S) (ec27162_4222_1_54 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) (Nat.add ec27162_4222_1_1308 ec27162_4222_1_1365) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_2187 A D κ H c S)) ec27162_4222_1_565 (Nat.mul (nat_lit 2) ec27162_4222_1_447) (ec27162_4222_1_1575 A D κ H c B S) (ec27162_4222_1_1374 A D κ H c B S (ec27162_4222_1_2187 A D κ H c S) ec27162_4222_1_447 (nat_lit 2) (ec27162_4222_1_2194 A D κ H c B S (nat_lit 1) (ec27162_4222_1_2187 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955163200)) (ec27162_4222_1_1583 A D κ H c B S))) (nat_lit 24) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27162_4222_1_1853 A D κ H c B S (ec27162_4222_1_1823 A D κ H c B K S g (ec27162_4222_1_1680 A D κ H c B K S g (ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_1113 Bool.false (nat_lit 49) (ec27162_4222_1_1375 A D κ H c B S (ec27162_4222_1_30 B) (ec27162_4222_1_837 A D κ H c S ec27162_4222_1_509) ec27162_4222_1_525 ec27162_4222_1_978 (ec27162_4222_1_2194 A D κ H c B S ec27162_4222_1_146 (ec27162_4222_1_30 B) (ec27162_4222_1_1020 A D κ H c S) (ec27162_4222_1_1576 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_1369 A D κ H c B S) (ec27162_4222_1_2185 A D κ H c S) ec27162_4222_1_509 ec27162_4222_1_607 ec27162_4222_1_623 (ec27162_4222_1_2192 A D κ H c B S ec27162_4222_1_369 (ec27162_4222_1_2185 A D κ H c S) (ec27162_4222_1_1232 A D κ H c B S) (ec27162_4222_1_1499 A D κ H c B S)) (ec27162_4222_1_1377 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_594 (nat_lit 2) (ec27162_4222_1_2192 A D κ H c B S ec27162_4222_1_330 ec27162_4222_1_475 (ec27162_4222_1_1132 A D κ H c B S) (ec27162_4222_1_1526 A D κ H c B S)))) (ec27162_4222_1_119 B (ec27162_4222_1_2190 A D κ H c S) (ec27162_4222_1_470 A D κ H c B K g) h)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_2198 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → (@LT.lt.{0} Real Real.instLT (ec27162_4222_1_835 A D κ H c S) B → False) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard B (ec27162_4222_1_835 A D κ H c S) (ec27162_4222_1_2197 A D κ H c B K S g)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

theorem ec26791_2786_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_3 g) ec26791_2786_1_289 → @LT.lt.{0} Real Real.instLT ec26791_2786_1_72 (ec26791_2786_1_3 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_256 ec26791_2786_1_289) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g ec26791_2786_1_72 (ec26791_2786_1_3 g) ec26791_2786_1_256 ec26791_2786_1_289 (ec26791_2786_1_675 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace Labels

variable {g} (v : g.Labels)

section

@[reducible] noncomputable def ec56481_3462_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) ec56481_3462_1_13

@[reducible] noncomputable def ec56481_3462_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) ec56481_3462_1_19

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

theorem ec74239_1292_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1292_1_187 P)

theorem ec74239_1292_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1292_1_187 P)

theorem ec74239_1292_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1292_1_187 P)

theorem ec74239_1292_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1292_1_187 P)

theorem ec74239_1292_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1292_1_187 P)

theorem ec74239_1292_1_193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1292_1_187 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1292_1_187 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1292_1_187 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


