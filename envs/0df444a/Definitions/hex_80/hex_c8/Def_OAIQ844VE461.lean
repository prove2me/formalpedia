-- Prove2me | Definitions.hex_80.hex_c8.Def_OAIQ844VE461
-- name    : OAIQ844VE461
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:09:07.506953+00:00
-- url     : https://prove2.me/theorems/80c8e908-93a7-5310-b632-0fd1cf8912bc
-- title:
--   Definitions bundle OAIQ844VE461 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 59 declarations of OpenAI's Lean: 6 definitions and 53 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1972`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_646`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_621`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_629`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_634`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE450`, `OAIQ844VE452`, `OAIQ844VE453` and `OAIQ844VE454` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE471`, `OAIQ844VE472`, `OAIQ844VE473` and `OAIQ844VE474`.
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
import Definitions.hex_3f.hex_0c.Def_OAIQ844VE450
import Definitions.hex_8a.hex_99.Def_OAIQ844VE452
import Definitions.hex_15.hex_d9.Def_OAIQ844VE453
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454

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
@[reducible] noncomputable def ec73929_6895_1_1972 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1966 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2042 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_2036 p ec_h0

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

include g

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_646 :
    Nat :=
  Nat.add ec27162_10641_1_326 ec27162_10641_1_503

omit g in
theorem ec27162_10641_1_948 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) ec27162_10641_1_360 (ec27162_10641_1_934 B K J) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)

omit g in
theorem ec27162_10641_1_987 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_468 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)

omit g in
theorem ec27162_10641_1_991 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_992 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add k l) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_993 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add k l) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_994 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add k l) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_997 :
    ∀ (B K J : Real) (L k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_986 B K J L)

omit g in
theorem ec27162_10641_1_1009 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add k l) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1013 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1014 :
    ∀ (B K J : Real) (L n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) ec27162_10641_1_81 ec27162_10641_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_10641_1_81) (Nat.mul n ec27162_10641_1_495) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_995 B K J L ec27162_10641_1_81 ec27162_10641_1_495

omit g in
theorem ec27162_10641_1_1022 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)) ec27162_10641_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_169 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec27162_10641_1_789 K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800000002640)) (ec27162_10641_1_1015 K J)

omit g in
theorem ec27162_10641_1_1043 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false B).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec27162_10641_1_1042 H B K h))

omit g in
theorem ec27162_10641_1_1045 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J)) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec27162_10641_1_44 B J).2.2.2.2.2.2.2.2.2.2.1 (ec27162_10641_1_1044 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1046 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec27162_10641_1_50 B K).2.2.2.2.2.2.2.2.2.2.1 ((ec27162_10641_1_50 B K).1 (ec27162_10641_1_241 H B K h) (ec27162_10641_1_1042 H B K h))

omit g in
theorem ec27162_10641_1_1069 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (ec27162_10641_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468 ec27162_10641_1_361) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_989 B K J L ec27162_10641_1_361 (ec27162_10641_1_12 B) (ec27162_10641_1_936 B K J L) (ec27162_10641_1_1061 B K J L)

omit g in
theorem ec27162_10641_1_1074 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (ec27162_10641_1_234 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_367 ec27162_10641_1_297) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1004 B K J L ec27162_10641_1_297 (ec27162_10641_1_234 B J) (ec27162_10641_1_938 B K J L) (ec27162_10641_1_1062 B K J L)

omit g in
theorem ec27162_10641_1_1077 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (ec27162_10641_1_38 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468 ec27162_10641_1_353) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_989 B K J L ec27162_10641_1_353 (ec27162_10641_1_38 K) (ec27162_10641_1_928 B K J L) (ec27162_10641_1_1070 B K J L)

omit g in
theorem ec27162_10641_1_1092 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468 ec27162_10641_1_252) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_989 B K J L ec27162_10641_1_252 B (ec27162_10641_1_857 B J L) (ec27162_10641_1_1088 B K J L)

omit g in
theorem ec27162_10641_1_1093 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_68 (ec27162_10641_1_567 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_68 (ec27162_10641_1_461 K J) (ec27162_10641_1_567 B J L) (ec27162_10641_1_1090 B K J L)

omit g in
theorem ec27162_10641_1_1095 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_16 ec27162_10641_1_195 :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_16 (ec27162_10641_1_397 B J L) ec27162_10641_1_195 (ec27162_10641_1_1093 B K J L)

omit g in
theorem ec27162_10641_1_1096 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) ec27162_10641_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_367 (nat_lit 1)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1004 B K J L (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328000)) (ec27162_10641_1_1095 B K J L)

omit g in
theorem ec27162_10641_1_1099 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_60 (ec27162_10641_1_422 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_60 ec27162_10641_1_347 (ec27162_10641_1_422 B J) (ec27162_10641_1_1098 B K J L)

omit g in
theorem ec27162_10641_1_1108 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (ec27162_10641_1_218 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468 ec27162_10641_1_2) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_989 B K J L ec27162_10641_1_2 (ec27162_10641_1_218 B J) ec27162_10641_1_193 (ec27162_10641_1_1099 B K J L)

omit g in
theorem ec27162_10641_1_1109 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_2 ec27162_10641_1_193 :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_2 (ec27162_10641_1_218 B J) ec27162_10641_1_193 (ec27162_10641_1_1099 B K J L)

omit g in
theorem ec27162_10641_1_1110 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_10641_1_218 B J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_468 ec27162_10641_1_2) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_987 B K J L ec27162_10641_1_2 (ec27162_10641_1_218 B J) ec27162_10641_1_193 (ec27162_10641_1_1099 B K J L)

omit g in
theorem ec27162_10641_1_1114 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.add ec27162_10641_1_500 ec27162_10641_1_300) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_802 K J ec27162_10641_1_500 ec27162_10641_1_300 Bool.false Bool.true (ec27162_10641_1_801 K J ec27162_10641_1_471 Bool.false (nat_lit 9) (ec27162_10641_1_796 K J ec27162_10641_1_140 (ec27162_10641_1_436 K J) ec27162_10641_1_256 ec27162_10641_1_308 (ec27162_10641_1_797 K J ec27162_10641_1_81 ec27162_10641_1_214 (nat_lit 20000000000) (ec27162_10641_1_794 K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800000002640)) (ec27162_10641_1_1015 K J))) (ec27162_10641_1_789 K J ec27162_10641_1_114 (ec27162_10641_1_436 K J) ec27162_10641_1_640 (ec27162_10641_1_793 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) (Nat.add ec27162_10641_1_452 ec27162_10641_1_702) ec27162_10641_1_140 (ec27162_10641_1_436 K J) (Nat.mul (nat_lit 20000000000) ec27162_10641_1_206) (ec27162_10641_1_184 ec27162_10641_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_775 K J) ec27162_10641_1_81 ec27162_10641_1_206 (nat_lit 20000000000) (ec27162_10641_1_771 K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80000000012)) (ec27162_10641_1_1016 K J))) (ec27162_10641_1_773 K J ec27162_10641_1_24 (ec27162_10641_1_436 K J) ec27162_10641_1_202 (ec27162_10641_1_981 K J)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec27162_10641_1_779 K J ec27162_10641_1_452 ec27162_10641_1_702 Bool.false Bool.false (ec27162_10641_1_777 K J ec27162_10641_1_140 (ec27162_10641_1_344 K) ec27162_10641_1_257 ec27162_10641_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_775 K J) ec27162_10641_1_81 ec27162_10641_1_213 (nat_lit 20000000000) (ec27162_10641_1_773 K J (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80000000012)) (ec27162_10641_1_1016 K J))) (ec27162_10641_1_771 K J ec27162_10641_1_75 (ec27162_10641_1_344 K) (ec27162_10641_1_602 K J) (ec27162_10641_1_931 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) (Nat.add ec27162_10641_1_437 ec27162_10641_1_433) ec27162_10641_1_140 (ec27162_10641_1_344 K) (Nat.mul (nat_lit 20000000000) ec27162_10641_1_174) (ec27162_10641_1_139 ec27162_10641_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_652 K) ec27162_10641_1_81 ec27162_10641_1_174 (nat_lit 20000000000) (ec27162_10641_1_653 K (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80000000012)) (ec27162_10641_1_925 K))) (ec27162_10641_1_654 K ec27162_10641_1_24 (ec27162_10641_1_344 K) ec27162_10641_1_202 (ec27162_10641_1_856 K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_652 K) ec27162_10641_1_437 ec27162_10641_1_433 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_652 K) ec27162_10641_1_399 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_652 K) ec27162_10641_1_141 (ec27162_10641_1_38 K) ec27162_10641_1_200 ec27162_10641_1_260 (ec27162_10641_1_660 K ec27162_10641_1_81 ec27162_10641_1_175 (nat_lit 10000000000) (ec27162_10641_1_654 K (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80000000012)) (ec27162_10641_1_925 K))) (ec27162_10641_1_653 K ec27162_10641_1_75 (ec27162_10641_1_38 K) (ec27162_10641_1_521 K) (ec27162_10641_1_651 K)) (ec27162_10641_1_176 (ec27162_10641_1_42 B) (ec27162_10641_1_38 K) (ec27162_10641_1_176 B (ec27162_10641_1_42 B) (ec27162_10641_1_176 ec27162_10641_1_522 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_10641_1_522 ec27162_10641_1_141 ec27162_10641_1_717) (ec27162_10641_1_76 H B K h)) (ec27162_10641_1_143 B)) (ec27162_10641_1_242 H B K h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_652 K) (ec27162_10641_1_70 K) (ec27162_10641_1_344 K) ec27162_10641_1_281 ec27162_10641_1_230 (ec27162_10641_1_660 K (ec27162_10641_1_38 K) ec27162_10641_1_254 (nat_lit 2) (ec27162_10641_1_654 K ec27162_10641_1_75 (ec27162_10641_1_38 K) (ec27162_10641_1_521 K) (ec27162_10641_1_651 K))) (ec27162_10641_1_653 K ec27162_10641_1_24 (ec27162_10641_1_344 K) ec27162_10641_1_202 (ec27162_10641_1_856 K)) (ec27162_10641_1_240 K))))) (ec27162_10641_1_779 K J ec27162_10641_1_334 ec27162_10641_1_629 Bool.false Bool.false (ec27162_10641_1_777 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_10641_1_7 J) (nat_lit 0) ec27162_10641_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_10641_1_775 K J)) (ec27162_10641_1_771 K J ec27162_10641_1_108 (ec27162_10641_1_7 J) (ec27162_10641_1_711 K J) (ec27162_10641_1_772 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_137 (ec27162_10641_1_7 J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_10641_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27162_10641_1_81 J hJ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_775 K J) (ec27162_10641_1_379 K J) (ec27162_10641_1_436 K J) ec27162_10641_1_498 ec27162_10641_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_10641_1_775 K J) (ec27162_10641_1_344 K) (ec27162_10641_1_7 J) ec27162_10641_1_295 ec27162_10641_1_319 (ec27162_10641_1_773 K J ec27162_10641_1_75 (ec27162_10641_1_344 K) (ec27162_10641_1_602 K J) (ec27162_10641_1_931 K J)) (ec27162_10641_1_773 K J ec27162_10641_1_108 (ec27162_10641_1_7 J) (ec27162_10641_1_711 K J) (ec27162_10641_1_772 K J))) (ec27162_10641_1_771 K J ec27162_10641_1_24 (ec27162_10641_1_436 K J) ec27162_10641_1_202 (ec27162_10641_1_981 K J)) (ec27162_10641_1_743 H B K h J hJ))))))) (ec27162_10641_1_801 K J ec27162_10641_1_263 Bool.true (nat_lit 199999999551) (ec27162_10641_1_799 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 (nat_lit 0) ec27162_10641_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_10641_1_790 K J)) (ec27162_10641_1_1022 K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec27162_10641_1_1123 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (ec27162_10641_1_111 B J) ec27162_10641_1_823 → @Eq.{1} Real (ec27162_10641_1_218 B J) (ec27162_10641_1_111 B J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_509 ec27162_10641_1_823) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_992 B K J L (ec27162_10641_1_218 B J) (ec27162_10641_1_111 B J) ec27162_10641_1_509 ec27162_10641_1_823 (ec27162_10641_1_1110 B K J L)

omit g in
theorem ec27162_10641_1_1129 :
    ∀ (B K J : Real) (L : Nat), @LE.le.{0} Real Real.instLE (ec27162_10641_1_42 B) (ec27162_10641_1_38 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_634 ec27162_10641_1_643) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_993 B K J L (ec27162_10641_1_42 B) (ec27162_10641_1_38 K) ec27162_10641_1_634 ec27162_10641_1_643 (ec27162_10641_1_987 B K J L ec27162_10641_1_304 (ec27162_10641_1_42 B) (ec27162_10641_1_880 B J L) (ec27162_10641_1_1084 B K J L)) (ec27162_10641_1_1077 B K J L)

omit g in
theorem ec27162_10641_1_1130 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_634 ec27162_10641_1_643) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_1129 B K J L (ec27162_10641_1_242 H B K h)

omit g in
theorem ec27162_10641_1_1131 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_669 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_578 B J L) (ec27162_10641_1_234 B J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_569 ec27162_10641_1_741) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1009 B K J L (ec27162_10641_1_669 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_578 B J L) (ec27162_10641_1_234 B J)) ec27162_10641_1_569 ec27162_10641_1_741 (ec27162_10641_1_1002 B K J L ec27162_10641_1_321 (ec27162_10641_1_669 B J L) (ec27162_10641_1_969 B K J L) (ec27162_10641_1_1056 B K J L)) (ec27162_10641_1_1012 B K J L (ec27162_10641_1_578 B J L) (ec27162_10641_1_234 B J) ec27162_10641_1_585 ec27162_10641_1_553 (ec27162_10641_1_1004 B K J L ec27162_10641_1_332 (ec27162_10641_1_578 B J L) (ec27162_10641_1_979 B K J L) (ec27162_10641_1_1040 B K J L)) (ec27162_10641_1_1074 B K J L))

omit g in
theorem ec27162_10641_1_1132 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_569 ec27162_10641_1_741) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1131 B K J L ((ec27162_10641_1_641 B J L).2.2.2.2.2.2.2.2.2.2.1 ((ec27162_10641_1_641 B J L).1 (ec27162_10641_1_710 B J L) (ec27162_10641_1_190 B J)))

omit g in
theorem ec27162_10641_1_1136 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819199)) ec27162_10641_1_804) Bool.false :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_804 Bool.false (nat_lit 819199) (ec27162_10641_1_1130 H B K h J L)

omit g in
theorem ec27162_10641_1_1144 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_397 B J L) (ec27162_10641_1_234 B J)) (Nat.add ec27162_10641_1_417 ec27162_10641_1_553) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1012 B K J L (ec27162_10641_1_397 B J L) (ec27162_10641_1_234 B J) ec27162_10641_1_417 ec27162_10641_1_553 (ec27162_10641_1_1004 B K J L ec27162_10641_1_16 (ec27162_10641_1_397 B J L) ec27162_10641_1_195 (ec27162_10641_1_1093 B K J L)) (ec27162_10641_1_1074 B K J L)

omit g in
theorem ec27162_10641_1_1161 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.add ec27162_10641_1_646 ec27162_10641_1_637) (Bool.or Bool.true Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_802 K J ec27162_10641_1_646 ec27162_10641_1_637 Bool.true Bool.true (ec27162_10641_1_802 K J ec27162_10641_1_326 ec27162_10641_1_503 Bool.false Bool.true (ec27162_10641_1_801 K J ec27162_10641_1_284 Bool.false (nat_lit 9) (ec27162_10641_1_796 K J ec27162_10641_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_244 (nat_lit 0) (ec27162_10641_1_794 K J ec27162_10641_1_31 ec27162_10641_1_137 ec27162_10641_1_197 (ec27162_10641_1_982 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_10641_1_790 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec27162_10641_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec27162_10641_1_801 K J ec27162_10641_1_467 Bool.true (nat_lit 63) (ec27162_10641_1_799 K J ec27162_10641_1_371 ec27162_10641_1_136 ec27162_10641_1_306 ec27162_10641_1_253 (ec27162_10641_1_797 K J ec27162_10641_1_347 ec27162_10641_1_296 (nat_lit 10) (ec27162_10641_1_794 K J ec27162_10641_1_58 ec27162_10641_1_347 ec27162_10641_1_377 (ec27162_10641_1_937 K J))) (ec27162_10641_1_798 K J ec27162_10641_1_81 ec27162_10641_1_221 (nat_lit 7) (ec27162_10641_1_1022 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 (Nat.add ec27162_10641_1_209 ec27162_10641_1_160) ec27162_10641_1_371 ec27162_10641_1_136 (Nat.mul (nat_lit 10) ec27162_10641_1_173) (Nat.mul (nat_lit 7) ec27162_10641_1_112) (ec27162_10641_1_612 ec27162_10641_1_347 ec27162_10641_1_173 (nat_lit 10) (ec27162_10641_1_606 ec27162_10641_1_30 ec27162_10641_1_347 ec27162_10641_1_217 ec27162_10641_1_601)) (ec27162_10641_1_617 ec27162_10641_1_81 ec27162_10641_1_112 (nat_lit 7) (ec27162_10641_1_603 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_10641_1_833)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_596 ec27162_10641_1_370 ec27162_10641_1_130 ec27162_10641_1_209 ec27162_10641_1_160 (ec27162_10641_1_617 ec27162_10641_1_347 ec27162_10641_1_164 (nat_lit 100) (ec27162_10641_1_603 ec27162_10641_1_30 ec27162_10641_1_347 ec27162_10641_1_217 ec27162_10641_1_601)) (ec27162_10641_1_612 ec27162_10641_1_81 ec27162_10641_1_121 (nat_lit 70) (ec27162_10641_1_606 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_10641_1_833)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec27162_10641_1_1114 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1170 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_397 B J L) (ec27162_10641_1_372 B J L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_430 ec27162_10641_1_494) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1009 B K J L (ec27162_10641_1_397 B J L) (ec27162_10641_1_372 B J L) ec27162_10641_1_430 ec27162_10641_1_494 (ec27162_10641_1_1002 B K J L ec27162_10641_1_16 (ec27162_10641_1_397 B J L) ec27162_10641_1_195 (ec27162_10641_1_1093 B K J L)) (ec27162_10641_1_1004 B K J L ec27162_10641_1_146 (ec27162_10641_1_372 B J L) (ec27162_10641_1_813 B K J L) (ec27162_10641_1_1085 B K J L))

omit g in
theorem ec27162_10641_1_1171 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_430 ec27162_10641_1_494) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1170 B K J L (ec27162_10641_1_272 B J L).1

omit g in
theorem ec27162_10641_1_1173 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_461 K J) (ec27162_10641_1_407 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_469 ec27162_10641_1_446) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_10641_1_1003 B K J L) (ec27162_10641_1_407 K J) (ec27162_10641_1_461 K J) ec27162_10641_1_469 ec27162_10641_1_446 (ec27162_10641_1_1002 B K J L ec27162_10641_1_123 (ec27162_10641_1_407 K J) (ec27162_10641_1_722 B K J L) (ec27162_10641_1_1087 B K J L)) (ec27162_10641_1_1004 B K J L ec27162_10641_1_68 (ec27162_10641_1_461 K J) (ec27162_10641_1_567 B J L) (ec27162_10641_1_1090 B K J L))

omit g in
theorem ec27162_10641_1_1174 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_469 ec27162_10641_1_446) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1173 B K J L (ec27162_10641_1_435 K J)

omit g in
theorem ec27162_10641_1_1186 :
    ∀ (B K J : Real) (L : Nat), @LT.lt.{0} Real Real.instLT ec27162_10641_1_370 ec27162_10641_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_528 ec27162_10641_1_416) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1011 B K J L ec27162_10641_1_370 ec27162_10641_1_130 ec27162_10641_1_528 ec27162_10641_1_416 (ec27162_10641_1_1010 B K J L ec27162_10641_1_347 ec27162_10641_1_516 (nat_lit 100) (ec27162_10641_1_1002 B K J L ec27162_10641_1_194 ec27162_10641_1_347 (ec27162_10641_1_850 B K J L) (ec27162_10641_1_1083 B K J L))) (ec27162_10641_1_1007 B K J L ec27162_10641_1_81 ec27162_10641_1_398 (nat_lit 70) (ec27162_10641_1_1096 B K J L))

omit g in
theorem ec27162_10641_1_1187 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_528 ec27162_10641_1_416) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1186 B K J L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_10641_1_1188 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_578 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_397 B J L) (ec27162_10641_1_234 B J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_589 ec27162_10641_1_705) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1009 B K J L (ec27162_10641_1_578 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_397 B J L) (ec27162_10641_1_234 B J)) ec27162_10641_1_589 ec27162_10641_1_705 (ec27162_10641_1_1002 B K J L ec27162_10641_1_332 (ec27162_10641_1_578 B J L) (ec27162_10641_1_979 B K J L) (ec27162_10641_1_1040 B K J L)) (ec27162_10641_1_1144 B K J L)

omit g in
theorem ec27162_10641_1_1190 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_589 ec27162_10641_1_705) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1188 B K J L ((ec27162_10641_1_512 B J L).2.2.2.2.2.2.2.2.2.2.1 (ec27162_10641_1_710 B J L))

omit g in
theorem ec27162_10641_1_1191 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT ec27162_10641_1_482 (ec27162_10641_1_436 K J) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) (Nat.add ec27162_10641_1_646 ec27162_10641_1_637) ec27162_10641_1_482 (ec27162_10641_1_436 K J) (Nat.add ec27162_10641_1_246 ec27162_10641_1_307) (ec27162_10641_1_179 ec27162_10641_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_10641_1_790 K J) ec27162_10641_1_137 ec27162_10641_1_365 ec27162_10641_1_246 ec27162_10641_1_307 (ec27162_10641_1_789 K J ec27162_10641_1_31 ec27162_10641_1_137 ec27162_10641_1_197 (ec27162_10641_1_982 K J)) (ec27162_10641_1_798 K J ec27162_10641_1_347 ec27162_10641_1_288 (nat_lit 64) (ec27162_10641_1_789 K J ec27162_10641_1_58 ec27162_10641_1_347 ec27162_10641_1_377 (ec27162_10641_1_937 K J)))) (ec27162_10641_1_794 K J ec27162_10641_1_114 (ec27162_10641_1_436 K J) ec27162_10641_1_640 (ec27162_10641_1_793 K J)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec27162_10641_1_1161 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1195 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_10641_1_407 K J) ec27162_10641_1_129 → False :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_10641_1_407 K J) ec27162_10641_1_129) (ec27162_10641_1_436 K J) ec27162_10641_1_482 (ec27162_10641_1_57 (nat_lit 64) (ec27162_10641_1_407 K J) ec27162_10641_1_81 (ec27162_10641_1_662 H B K h J hJ)) (ec27162_10641_1_1191 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1196 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT ec27162_10641_1_129 (ec27162_10641_1_407 K J) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec27162_10641_1_415 K J ec27162_10641_1_129 (ec27162_10641_1_1195 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1199 :
    ∀ (B K J : Real) (L : Nat), @LT.lt.{0} Real Real.instLT ec27162_10641_1_129 (ec27162_10641_1_407 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_429 ec27162_10641_1_470) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1011 B K J L ec27162_10641_1_129 (ec27162_10641_1_407 K J) ec27162_10641_1_429 ec27162_10641_1_470 (ec27162_10641_1_1010 B K J L ec27162_10641_1_81 ec27162_10641_1_392 (nat_lit 18446744073709551616) (ec27162_10641_1_1002 B K J L (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328000)) (ec27162_10641_1_1095 B K J L))) (ec27162_10641_1_1089 B K J L)

omit g in
theorem ec27162_10641_1_1209 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_274 B J) (ec27162_10641_1_218 B J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_631 ec27162_10641_1_505) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_992 B K J L (ec27162_10641_1_274 B J) (ec27162_10641_1_218 B J) ec27162_10641_1_631 ec27162_10641_1_505 (ec27162_10641_1_987 B K J L ec27162_10641_1_294 (ec27162_10641_1_274 B J) (ec27162_10641_1_868 B J L) (ec27162_10641_1_1086 B K J L)) (ec27162_10641_1_1108 B K J L)

omit g in
theorem ec27162_10641_1_1210 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_631 ec27162_10641_1_505) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1209 B K J L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_10641_1_234 B J) (ec27162_10641_1_149 B J) (ec27162_10641_1_191 B J))

omit g in
theorem ec27162_10641_1_1212 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ (nat_lit 819199)) ec27162_10641_1_742) Bool.false :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L ec27162_10641_1_742 Bool.false (nat_lit 819199) (ec27162_10641_1_1210 B K J L)

omit g in
theorem ec27162_10641_1_1215 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_808 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_749 ec27162_10641_1_808) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_749 ec27162_10641_1_808 Bool.false Bool.false (ec27162_10641_1_1212 B K J L)

omit g in
theorem ec27162_10641_1_1250 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_749 ec27162_10641_1_808) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_1215 B K J L (ec27162_10641_1_1136 H B K h J L)

omit g in
theorem ec27162_10641_1_1251 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) ec27162_10641_1_964 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.add ec27162_10641_1_877 ec27162_10641_1_964) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (L : Nat) ↦ ec27162_10641_1_991 B K J L ec27162_10641_1_877 ec27162_10641_1_964 Bool.false Bool.true (ec27162_10641_1_1250 H B K h J L)

omit g in
theorem ec27162_10641_1_1252 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_429 ec27162_10641_1_470) Bool.true :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (L : Nat) ↦ ec27162_10641_1_1199 B K J L (ec27162_10641_1_1196 H B K h J hJ)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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
@[reducible] noncomputable def ec27420_2864_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_44 (ec27420_2864_1_293 P) (ec27420_2864_1_510 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec27420_2864_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec27420_2864_1_73 (ec27420_2864_1_284 P) ec27420_2864_1_525

omit hy in
@[reducible] noncomputable def ec27420_2864_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_45 (ec27420_2864_1_385 P) (ec27420_2864_1_507 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


