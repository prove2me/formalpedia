-- Prove2me | Definitions.hex_3c.hex_2e.Def_OAIQ844VE319
-- name    : OAIQ844VE319
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:29:55.955574+00:00
-- url     : https://prove2.me/theorems/3c2efbb5-aed5-50da-b86c-df9389148cbc
-- title:
--   Definitions bundle OAIQ844VE319 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 118 declarations of OpenAI's Lean: 38 definitions and 80 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_70`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1038`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1059`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1383`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1424`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1447`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1787`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1877`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_451`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_484`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_503`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_529`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_537`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_545`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_602`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_608`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_620`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_708`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_721`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_736`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_737`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_772`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_814`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_818`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_840`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_853`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_866`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_925`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_958`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301` and `OAIQ844VE302` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE336`, `OAIQ844VE337`, `OAIQ844VE339` and `OAIQ844VE340`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_76.hex_d2.Def_OAIQ844VE301
import Definitions.hex_3c.hex_9b.Def_OAIQ844VE302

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

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_70 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_50 (ec73929_6895_1_46 B K H a)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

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
@[reducible] noncomputable def ec27162_8072_1_451 :
    Nat :=
  ec27162_8072_1_428 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_484 :
    Nat :=
  ec27162_8072_1_412 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_503 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_321

omit g in
@[reducible] noncomputable def ec27162_8072_1_529 :
    Nat :=
  ec27162_8072_1_372 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_537 :
    Nat :=
  ec27162_8072_1_390 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_545 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_317

omit g in
@[reducible] noncomputable def ec27162_8072_1_565 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_476

omit g in
@[reducible] noncomputable def ec27162_8072_1_571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_476

omit g in
@[reducible] noncomputable def ec27162_8072_1_602 :
    Nat :=
  ec27162_8072_1_565 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_608 :
    Nat :=
  ec27162_8072_1_583 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_620 :
    Nat :=
  ec27162_8072_1_587 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_708 :
    Nat :=
  ec27162_8072_1_571 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_721 :
    Nat :=
  ec27162_8072_1_577 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_736 :
    Nat :=
  ec27162_8072_1_574 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_737 :
    Nat :=
  ec27162_8072_1_584 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_772 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5629499534213112)) ec27162_8072_1_503

omit g in
@[reducible] noncomputable def ec27162_8072_1_814 :
    Nat :=
  ec27162_8072_1_571 ec27162_8072_1_120

omit g in
@[reducible] noncomputable def ec27162_8072_1_818 :
    Nat :=
  ec27162_8072_1_387 ec27162_8072_1_207

omit g in
@[reducible] noncomputable def ec27162_8072_1_840 :
    Nat :=
  Nat.mul (nat_lit 52693) ec27162_8072_1_708

omit g in
@[reducible] noncomputable def ec27162_8072_1_853 :
    Nat :=
  ec27162_8072_1_565 ec27162_8072_1_120

omit g in
@[reducible] noncomputable def ec27162_8072_1_866 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_602

omit g in
@[reducible] noncomputable def ec27162_8072_1_925 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_602

omit g in
@[reducible] noncomputable def ec27162_8072_1_958 :
    Nat :=
  Nat.add ec27162_8072_1_814 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1014 :
    Nat :=
  ec27162_8072_1_565 ec27162_8072_1_221

omit g in
@[reducible] noncomputable def ec27162_8072_1_1027 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7249)) ec27162_8072_1_866

omit g in
@[reducible] noncomputable def ec27162_8072_1_1038 :
    Nat :=
  ec27162_8072_1_565 ec27162_8072_1_314

omit g in
@[reducible] noncomputable def ec27162_8072_1_1059 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_1014

omit g in
@[reducible] noncomputable def ec27162_8072_1_1081 :
    Nat :=
  ec27162_8072_1_571 ec27162_8072_1_314

omit g in
@[reducible] noncomputable def ec27162_8072_1_1098 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_958

omit g in
@[reducible] noncomputable def ec27162_8072_1_1130 :
    Nat :=
  Nat.mul (nat_lit 58) ec27162_8072_1_1038

omit g in
@[reducible] noncomputable def ec27162_8072_1_1141 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1081

omit g in
@[reducible] noncomputable def ec27162_8072_1_1383 :
    Nat :=
  Nat.add ec27162_8072_1_840 ec27162_8072_1_1059

omit g in
@[reducible] noncomputable def ec27162_8072_1_1424 :
    Nat :=
  Nat.add ec27162_8072_1_1141 ec27162_8072_1_925

omit g in
@[reducible] noncomputable def ec27162_8072_1_1447 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1383

omit g in
@[reducible] noncomputable def ec27162_8072_1_1500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74239)) ec27162_8072_1_1424

omit g in
theorem ec27162_8072_1_1720 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_217 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)

omit g in
theorem ec27162_8072_1_1730 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_217 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1787 :
    Nat :=
  Nat.add ec27162_8072_1_1447 ec27162_8072_1_1027

omit g in
@[reducible] noncomputable def ec27162_8072_1_1877 :
    Nat :=
  Nat.add ec27162_8072_1_1098 ec27162_8072_1_1500

omit g in
theorem ec27162_8072_1_1923 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_355 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735

omit g in
theorem ec27162_8072_1_1944 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1932 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1932 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1932

omit g in
theorem ec27162_8072_1_1947 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1932 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1932 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1932

omit g in
theorem ec27162_8072_1_2011 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_193 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)

omit g in
theorem ec27162_8072_1_2014 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1993 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1993 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1993 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1993 H B)

omit g in
theorem ec27162_8072_1_2056 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)

omit g in
theorem ec27162_8072_1_2061 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)

omit g in
theorem ec27162_8072_1_2063 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)

omit g in
theorem ec27162_8072_1_2065 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2055 H K)

omit g in
theorem ec27162_8072_1_2231 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)

omit g in
theorem ec27162_8072_1_2270 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)

omit g in
theorem ec27162_8072_1_2291 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2265 H K)

omit g in
theorem ec27162_8072_1_2388 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_2034 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_1535 H B) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_2034 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1535 H B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_2034 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_2034 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_1535 H B) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1535 H B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2034 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1535 H B)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2034 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1535 H B)))))))) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)).2.2.2.2.2.2

omit g in
theorem ec27162_8072_1_2412 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)

omit g in
theorem ec27162_8072_1_2413 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_476 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)

omit g in
theorem ec27162_8072_1_2416 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_476 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)

omit g in
theorem ec27162_8072_1_2421 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)

omit g in
theorem ec27162_8072_1_2478 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)

omit g in
theorem ec27162_8072_1_2643 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_338 (ec27162_8072_1_1581 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2061 H K ec27162_8072_1_338 (ec27162_8072_1_266 K) (ec27162_8072_1_1581 H K) (ec27162_8072_1_2063 H K)

omit g in
theorem ec27162_8072_1_2749 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_162 (ec27162_8072_1_1354 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2061 H K ec27162_8072_1_162 (ec27162_8072_1_108 H) (ec27162_8072_1_1354 H K) (ec27162_8072_1_2643 H K)

omit g in
theorem ec27162_8072_1_2765 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) ec27162_8072_1_314 (ec27162_8072_1_2101 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2412 H B ec27162_8072_1_314 ec27162_8072_1_1179 (ec27162_8072_1_2101 H B) (ec27162_8072_1_2421 H B)

omit g in
theorem ec27162_8072_1_2800 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_2061 H K ec27162_8072_1_84 (ec27162_8072_1_928 H K) ec27162_8072_1_724 (ec27162_8072_1_2749 H K)

omit g in
theorem ec27162_8072_1_2860 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) ec27162_8072_1_221 ec27162_8072_1_1234 :=
  fun (H B : Real) ↦ ec27162_8072_1_2412 H B ec27162_8072_1_221 (ec27162_8072_1_1564 H B) ec27162_8072_1_1234 (ec27162_8072_1_2765 H B)

omit g in
theorem ec27162_8072_1_2884 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) ec27162_8072_1_120 ec27162_8072_1_709 :=
  fun (H B : Real) ↦ ec27162_8072_1_2412 H B ec27162_8072_1_120 ec27162_8072_1_416 ec27162_8072_1_709 (ec27162_8072_1_2860 H B)

omit g in
theorem ec27162_8072_1_3403 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2000 H B

omit g in
theorem ec27162_8072_1_3440 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1993 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1993 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1993 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ ec27162_8072_1_2014 H B

omit g in
theorem ec27162_8072_1_3515 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_2800 H K

omit g in
theorem ec27162_8072_1_3582 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2291 H K

omit g in
theorem ec27162_8072_1_3602 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2270 H K

omit g in
theorem ec27162_8072_1_3608 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2065 H K

omit g in
theorem ec27162_8072_1_3796 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3608 H K

omit g in
theorem ec27162_8072_1_3808 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3582 H K

omit g in
theorem ec27162_8072_1_3830 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3602 H K

omit g in
theorem ec27162_8072_1_3985 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3808 H K

omit g in
theorem ec27162_8072_1_4082 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3796 H K

omit g in
theorem ec27162_8072_1_4109 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3830 H K

omit g in
theorem ec27162_8072_1_4390 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3985 H K

omit g in
theorem ec27162_8072_1_4524 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4109 H K

omit g in
theorem ec27162_8072_1_4548 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4082 H K

omit g in
theorem ec27162_8072_1_4831 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4548 H K

omit g in
theorem ec27162_8072_1_4859 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4390 H K

omit g in
theorem ec27162_8072_1_4862 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4524 H K

omit g in
theorem ec27162_8072_1_4996 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4831 H K

omit g in
theorem ec27162_8072_1_5130 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4859 H K

omit g in
theorem ec27162_8072_1_5131 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4862 H K

omit g in
theorem ec27162_8072_1_5325 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5130 H K

omit g in
theorem ec27162_8072_1_5355 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5131 H K

omit g in
theorem ec27162_8072_1_5407 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4996 H K

omit g in
theorem ec27162_8072_1_5634 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5407 H K

omit g in
theorem ec27162_8072_1_5702 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5355 H K

omit g in
theorem ec27162_8072_1_5784 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5325 H K

omit g in
theorem ec27162_8072_1_6001 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5784 H K

omit g in
theorem ec27162_8072_1_6035 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5634 H K

omit g in
theorem ec27162_8072_1_6048 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5702 H K

omit g in
theorem ec27162_8072_1_6272 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6048 H K

omit g in
theorem ec27162_8072_1_6286 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6035 H K

omit g in
theorem ec27162_8072_1_6330 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6001 H K

omit g in
theorem ec27162_8072_1_6411 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6272 H K

omit g in
theorem ec27162_8072_1_6413 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6286 H K

omit g in
theorem ec27162_8072_1_6447 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6330 H K

omit g in
theorem ec27162_8072_1_6598 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6447 H K

omit g in
theorem ec27162_8072_1_6655 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6413 H K

omit g in
theorem ec27162_8072_1_6705 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6411 H K

omit g in
theorem ec27162_8072_1_6803 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6705 H K

omit g in
theorem ec27162_8072_1_6825 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6598 H K

omit g in
theorem ec27162_8072_1_6915 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6655 H K

omit g in
theorem ec27162_8072_1_6964 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6803 H K

omit g in
theorem ec27162_8072_1_7003 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6915 H K

omit g in
theorem ec27162_8072_1_7058 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6825 H K

omit g in
theorem ec27162_8072_1_7190 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6964 H K

omit g in
theorem ec27162_8072_1_7227 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7058 H K

omit g in
theorem ec27162_8072_1_7274 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7003 H K

omit g in
theorem ec27162_8072_1_7431 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7227 H K

omit g in
theorem ec27162_8072_1_7432 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7274 H K

omit g in
theorem ec27162_8072_1_7468 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7190 H K

omit g in
theorem ec27162_8072_1_7531 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2265 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7431 H K

omit g in
theorem ec27162_8072_1_7534 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7468 H K

omit g in
theorem ec27162_8072_1_7538 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7432 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


