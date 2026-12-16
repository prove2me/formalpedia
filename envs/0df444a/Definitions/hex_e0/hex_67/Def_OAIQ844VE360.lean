-- Prove2me | Definitions.hex_e0.hex_67.Def_OAIQ844VE360
-- name    : OAIQ844VE360
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:06:31.210091+00:00
-- url     : https://prove2.me/theorems/e06718c2-8c0a-509c-a16c-0c88d230f577
-- title:
--   Definitions bundle OAIQ844VE360 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 64 declarations of OpenAI's Lean: 16 definitions and 48 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_74`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2507`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2640`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2649`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2662`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2669`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2739`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2823`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2826`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2883`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2895`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2937`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2953`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_573`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE345`, `OAIQ844VE346`, `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE349` and `OAIQ844VE352` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE368`, `OAIQ844VE369`, `OAIQ844VE370` and `OAIQ844VE371`.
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
import Definitions.hex_8c.hex_01.Def_OAIQ844VE345
import Definitions.hex_ef.hex_ea.Def_OAIQ844VE346
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_09.hex_b4.Def_OAIQ844VE348
import Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
import Definitions.hex_36.hex_63.Def_OAIQ844VE352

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
@[reducible] noncomputable def ec73929_4268_1_118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_115

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_74 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_39 B K H a) ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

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

omit g in
@[reducible] noncomputable def ec27162_8072_1_2116 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_2106

omit g in
@[reducible] noncomputable def ec27162_8072_1_2507 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2498

omit g in
@[reducible] noncomputable def ec27162_8072_1_2640 :
    Nat :=
  Nat.add ec27162_8072_1_2116 ec27162_8072_1_2417

omit g in
@[reducible] noncomputable def ec27162_8072_1_2649 :
    Nat :=
  ec27162_8072_1_81 ec27162_8072_1_2640

omit g in
@[reducible] noncomputable def ec27162_8072_1_2662 :
    Nat :=
  Nat.add ec27162_8072_1_2045 ec27162_8072_1_2534

omit g in
@[reducible] noncomputable def ec27162_8072_1_2669 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2662

omit g in
@[reducible] noncomputable def ec27162_8072_1_2739 :
    Nat :=
  Nat.add ec27162_8072_1_2530 ec27162_8072_1_2507

omit g in
@[reducible] noncomputable def ec27162_8072_1_2823 :
    Nat :=
  Nat.add ec27162_8072_1_2512 ec27162_8072_1_2739

omit g in
@[reducible] noncomputable def ec27162_8072_1_2826 :
    Nat :=
  Nat.add ec27162_8072_1_2685 ec27162_8072_1_2649

omit g in
@[reducible] noncomputable def ec27162_8072_1_2883 :
    Nat :=
  Nat.add ec27162_8072_1_2669 ec27162_8072_1_2826

omit g in
@[reducible] noncomputable def ec27162_8072_1_2895 :
    Nat :=
  Nat.add ec27162_8072_1_2772 ec27162_8072_1_2823

omit g in
@[reducible] noncomputable def ec27162_8072_1_2937 :
    Nat :=
  Nat.add ec27162_8072_1_2878 ec27162_8072_1_2883

omit g in
theorem ec27162_8072_1_2948 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_146 H K (ec27162_8072_1_2947 A D κ H c B K g) (ec27162_8072_1_827 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2953 :
    Nat :=
  Nat.add ec27162_8072_1_2895 ec27162_8072_1_2937

omit g in
theorem ec27162_8072_1_2974 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1329 B) H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_8072_1_1398 H B).1 (ec27162_8072_1_334 (ec27162_8072_1_1615 B) (Nat.add ec27162_8072_1_607 ec27162_8072_1_1120) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1343 B) (nat_lit 0) ec27162_8072_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_8072_1_1721 B)) (ec27162_8072_1_1717 B (nat_lit 1) (ec27162_8072_1_1343 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_8072_1_2520 B)) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1721 B) ec27162_8072_1_607 ec27162_8072_1_1120 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1721 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (nat_lit 0) ec27162_8072_1_497 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_1721 B)) (ec27162_8072_1_1736 B ec27162_8072_1_12 B (ec27162_8072_1_1474 B) (ec27162_8072_1_1716 B)) (ec27162_8072_1_2946 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_1721 B) B (ec27162_8072_1_1400 B) ec27162_8072_1_515 ec27162_8072_1_493 (ec27162_8072_1_1717 B ec27162_8072_1_12 B (ec27162_8072_1_1474 B) (ec27162_8072_1_1716 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1721 B) (ec27162_8072_1_1343 B) ec27162_8072_1_346 (nat_lit 100) (ec27162_8072_1_1736 B (nat_lit 1) (ec27162_8072_1_1343 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_8072_1_2520 B))) (ec27162_8072_1_2289 B)))) (ec27162_8072_1_2948 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3101 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT ec27162_8072_1_425 ec27162_8072_1_1206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1436 ec27162_8072_1_1515) Bool.true :=
  fun (H B K : Real) ↦ ec27162_8072_1_2811 H B K ec27162_8072_1_425 ec27162_8072_1_1206 ec27162_8072_1_1436 ec27162_8072_1_1515 (ec27162_8072_1_2808 H B K ec27162_8072_1_276 ec27162_8072_1_1365 (nat_lit 69) (ec27162_8072_1_2805 H B K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2186836)) (ec27162_8072_1_2989 H B K))) (ec27162_8072_1_2830 H B K (nat_lit 100) (ec27162_8072_1_2987 H B K))

omit g in
theorem ec27162_8072_1_3102 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1436 ec27162_8072_1_1515) Bool.true :=
  fun (H B K : Real) ↦ ec27162_8072_1_3101 H B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g in
theorem ec27162_8072_1_3110 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 2060)) ec27162_8072_1_2105) Bool.true :=
  fun (H B K : Real) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2105 Bool.true (nat_lit 2060) (ec27162_8072_1_3102 H B K)

omit g in
theorem ec27162_8072_1_3113 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2139 ec27162_8072_1_2313) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2139 ec27162_8072_1_2313 Bool.true Bool.false (ec27162_8072_1_3110 H B K)

omit g in
theorem ec27162_8072_1_3131 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2385 ec27162_8072_1_2306) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2385 ec27162_8072_1_2306 Bool.false Bool.false (ec27162_8072_1_2809 H B K ec27162_8072_1_2371 Bool.false (nat_lit 6399) (ec27162_8072_1_2814 H B K ec27162_8072_1_148 ec27162_8072_1_1536 ec27162_8072_1_1814 ec27162_8072_1_1740 (ec27162_8072_1_2805 H B K ec27162_8072_1_1210 ec27162_8072_1_148 (ec27162_8072_1_2736 H B K) (ec27162_8072_1_2952 H B K)) (ec27162_8072_1_2806 H B K ec27162_8072_1_1121 ec27162_8072_1_1536 (ec27162_8072_1_2629 H B K) (ec27162_8072_1_2966 H B K)) ec27162_8072_1_2100)) (ec27162_8072_1_3022 H B K)

omit g in
theorem ec27162_8072_1_3185 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1551 H K) (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3173 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_1551 H K) ec27162_8072_1_1253 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_1551 H K) (ec27162_8072_1_111 K) (ec27162_8072_1_108 H) ec27162_8072_1_716 ec27162_8072_1_918 (ec27162_8072_1_1546 H K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2373 H K)) (ec27162_8072_1_1550 H K ec27162_8072_1_176 (ec27162_8072_1_108 H) (ec27162_8072_1_1119 K) (ec27162_8072_1_1540 H K)) (ec27162_8072_1_1046 A D κ H c B K g (ec27162_8072_1_2947 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_3196 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 (ec27162_8072_1_235 H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_525 (ec27162_8072_1_1319 H K) ec27162_8072_1_1841 ec27162_8072_1_386 (ec27162_8072_1_235 H) ec27162_8072_1_652 ec27162_8072_1_950 (ec27162_8072_1_1573 H K ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_1550 H K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2583 H K))) (ec27162_8072_1_1574 H K (ec27162_8072_1_108 H) ec27162_8072_1_917 (nat_lit 256) (ec27162_8072_1_1546 H K ec27162_8072_1_176 (ec27162_8072_1_108 H) (ec27162_8072_1_1119 K) (ec27162_8072_1_1540 H K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3185 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3204 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_862 ec27162_8072_1_1140) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2455 H B ec27162_8072_1_386 (ec27162_8072_1_235 H) ec27162_8072_1_862 ec27162_8072_1_1140 (ec27162_8072_1_2517 H B (nat_lit 5865) (ec27162_8072_1_2906 H B)) (ec27162_8072_1_2458 H B (ec27162_8072_1_108 H) ec27162_8072_1_1075 (nat_lit 256) (ec27162_8072_1_2447 H B ec27162_8072_1_361 (ec27162_8072_1_108 H) (ec27162_8072_1_2319 H B) (ec27162_8072_1_2450 H B))) (ec27162_8072_1_3196 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3205 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.mul (Nat.succ (nat_lit 159)) ec27162_8072_1_1413) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2457 H B ec27162_8072_1_1413 Bool.true (nat_lit 159) (ec27162_8072_1_3204 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3206 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) ec27162_8072_1_1768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_1497 ec27162_8072_1_1768) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2460 H B ec27162_8072_1_1497 ec27162_8072_1_1768 Bool.true Bool.false (ec27162_8072_1_3205 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3213 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B))) (Nat.mul (nat_lit 4) ec27162_8072_1_2260) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (Nat.add (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec27162_8072_1_2260) ec27162_8072_1_2018)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) s → @LE.le.{0} Real Real.instLE (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) ec27162_8072_1_2018 (Nat.mul (nat_lit 4) ec27162_8072_1_2260) (ec27162_8072_1_3178 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3224 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2139 ec27162_8072_1_2313) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3113 H B K (ec27162_8072_1_3019 H B K)

omit g in
theorem ec27162_8072_1_3229 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2656 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2605 ec27162_8072_1_2656) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2605 ec27162_8072_1_2656 Bool.true Bool.false (ec27162_8072_1_3224 H B K)

omit g in
theorem ec27162_8072_1_3244 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (Nat.add (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec27162_8072_1_2260) ec27162_8072_1_2018)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) s → @LE.le.{0} Real Real.instLE (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3213 A D κ H c B S (ec27162_8072_1_2924 A D κ H c B S (ec27162_8072_1_1486 H B) ec27162_8072_1_2260 (nat_lit 4) (ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1628 (ec27162_8072_1_1486 H B) (ec27162_8072_1_2912 A D κ H c B S) (ec27162_8072_1_2916 A D κ H c B S)))

omit g in
theorem ec27162_8072_1_3245 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (Nat.add (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) (Nat.mul (Nat.succ (nat_lit 409599)) (Nat.add (Nat.mul (nat_lit 4) ec27162_8072_1_2260) ec27162_8072_1_2018)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) s → @LE.le.{0} Real Real.instLE (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3244 A D κ H c B S (nat_lit 409599)

omit g in
theorem ec27162_8072_1_3246 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) s → @LE.le.{0} Real Real.instLE (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3245 A D κ H c B S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_8072_1_3247 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) Bool.true → @LE.le.{0} Real Real.instLE (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_1486 H B)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3246 A D κ H c B S Bool.true

omit g in
theorem ec27162_8072_1_3259 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_1497 ec27162_8072_1_1768) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3206 A D κ H c B K g (ec27162_8072_1_2457 H B ec27162_8072_1_1692 Bool.false (nat_lit 40959) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1410 B) (ec27162_8072_1_108 H)) (ec27162_8072_1_1564 H B) ec27162_8072_1_1422 ec27162_8072_1_875 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_2451 H B) (ec27162_8072_1_1410 B) (ec27162_8072_1_108 H) ec27162_8072_1_964 ec27162_8072_1_1048 (ec27162_8072_1_2452 H B ec27162_8072_1_187 (ec27162_8072_1_1410 B) (ec27162_8072_1_1875 H B) (ec27162_8072_1_2778 H B)) (ec27162_8072_1_2452 H B ec27162_8072_1_361 (ec27162_8072_1_108 H) (ec27162_8072_1_2319 H B) (ec27162_8072_1_2450 H B))) (ec27162_8072_1_2447 H B ec27162_8072_1_122 (ec27162_8072_1_1564 H B) ec27162_8072_1_653 (ec27162_8072_1_2870 H B)) ((ec27162_8072_1_1398 H B).2.2.2.2.2.2.2.2.2.2.1 (ec27162_8072_1_2974 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_3303 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2605 ec27162_8072_1_2656) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3229 H B K (ec27162_8072_1_3131 H B K)

omit g in
theorem ec27162_8072_1_3348 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_1449 ec27162_8072_1_2288) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3294 A D κ H c B K g (ec27162_8072_1_3259 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3349 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2631 ec27162_8072_1_2789) (Bool.or Bool.true Bool.true) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3238 H B K (ec27162_8072_1_3303 H B K)

omit g in
theorem ec27162_8072_1_3350 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_435 (ec27162_8072_1_1634 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) (Nat.add ec27162_8072_1_1449 ec27162_8072_1_2288) ec27162_8072_1_435 (ec27162_8072_1_1634 H B) (Nat.mul (nat_lit 52693) ec27162_8072_1_627) (Nat.mul (nat_lit 1280) ec27162_8072_1_803) (ec27162_8072_1_2458 H B ec27162_8072_1_276 ec27162_8072_1_627 (nat_lit 52693) (ec27162_8072_1_2447 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7236224)) (ec27162_8072_1_2892 H B))) (ec27162_8072_1_2459 H B (ec27162_8072_1_1564 H B) ec27162_8072_1_803 (nat_lit 1280) (ec27162_8072_1_2452 H B ec27162_8072_1_122 (ec27162_8072_1_1564 H B) ec27162_8072_1_653 (ec27162_8072_1_2870 H B))) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3348 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3353 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2907 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2868 ec27162_8072_1_2907) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2868 ec27162_8072_1_2907 Bool.true Bool.false (ec27162_8072_1_3349 H B K)

omit g in
theorem ec27162_8072_1_3354 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.add ec27162_8072_1_758 ec27162_8072_1_953) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2405 H B ec27162_8072_1_435 (ec27162_8072_1_1634 H B) ec27162_8072_1_758 ec27162_8072_1_953 (ec27162_8072_1_2409 H B ec27162_8072_1_276 ec27162_8072_1_480 (nat_lit 52693) (ec27162_8072_1_2396 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14148703232)) (ec27162_8072_1_2838 H B))) (ec27162_8072_1_2401 H B (ec27162_8072_1_1564 H B) ec27162_8072_1_885 (nat_lit 1280) (ec27162_8072_1_2398 H B ec27162_8072_1_200 (ec27162_8072_1_1564 H B) (ec27162_8072_1_1816 H B) (ec27162_8072_1_2397 H B))) (ec27162_8072_1_3350 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3356 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_8072_1_1286) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2402 H B ec27162_8072_1_1286 Bool.true (nat_lit 65535) (ec27162_8072_1_3354 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3357 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) ec27162_8072_1_1640 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.add ec27162_8072_1_1355 ec27162_8072_1_1640) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2391 H B) ec27162_8072_1_1355 ec27162_8072_1_1640 Bool.true Bool.true (ec27162_8072_1_3356 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3358 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add ec27162_8072_1_840 ec27162_8072_1_1059) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2426 H B ec27162_8072_1_435 (ec27162_8072_1_1634 H B) ec27162_8072_1_840 ec27162_8072_1_1059 (ec27162_8072_1_2427 H B ec27162_8072_1_276 ec27162_8072_1_708 (nat_lit 52693) (ec27162_8072_1_2413 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5179720)) (ec27162_8072_1_2884 H B))) (ec27162_8072_1_2430 H B (ec27162_8072_1_1564 H B) ec27162_8072_1_1014 (nat_lit 1280) (ec27162_8072_1_2416 H B ec27162_8072_1_221 (ec27162_8072_1_1564 H B) ec27162_8072_1_1234 (ec27162_8072_1_2765 H B))) (ec27162_8072_1_3350 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3359 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.mul (Nat.succ (nat_lit 9)) ec27162_8072_1_1383) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2425 H B ec27162_8072_1_1383 Bool.true (nat_lit 9) (ec27162_8072_1_3358 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3360 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) ec27162_8072_1_1027 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add ec27162_8072_1_1447 ec27162_8072_1_1027) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2429 H B ec27162_8072_1_1447 ec27162_8072_1_1027 Bool.true Bool.true (ec27162_8072_1_3359 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3361 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add ec27162_8072_1_1447 ec27162_8072_1_1027) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3360 A D κ H c B K g (ec27162_8072_1_2425 H B ec27162_8072_1_866 Bool.true (nat_lit 7249) (ec27162_8072_1_2426 H B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_2420 H B)) (ec27162_8072_1_2901 H B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec27162_8072_1_3366 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add ec27162_8072_1_1877 ec27162_8072_1_1787) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2429 H B ec27162_8072_1_1877 ec27162_8072_1_1787 Bool.true Bool.true (ec27162_8072_1_2429 H B ec27162_8072_1_1098 ec27162_8072_1_1500 Bool.false Bool.true (ec27162_8072_1_2425 H B ec27162_8072_1_958 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2420 H B) ec27162_8072_1_416 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_814 (nat_lit 0) (ec27162_8072_1_2413 H B ec27162_8072_1_120 ec27162_8072_1_416 ec27162_8072_1_709 (ec27162_8072_1_2860 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_8072_1_2420 H B)) ec27162_8072_1_791)) (ec27162_8072_1_2425 H B ec27162_8072_1_1424 Bool.true (nat_lit 74239) (ec27162_8072_1_2426 H B ec27162_8072_1_1197 ec27162_8072_1_417 ec27162_8072_1_1141 ec27162_8072_1_925 (ec27162_8072_1_2427 H B ec27162_8072_1_1179 ec27162_8072_1_1081 (nat_lit 10) (ec27162_8072_1_2413 H B ec27162_8072_1_314 ec27162_8072_1_1179 (ec27162_8072_1_2101 H B) (ec27162_8072_1_2421 H B))) (ec27162_8072_1_2430 H B ec27162_8072_1_276 ec27162_8072_1_602 (nat_lit 7) (ec27162_8072_1_2901 H B)) ec27162_8072_1_2914))) (ec27162_8072_1_3361 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3368 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.add ec27162_8072_1_1355 ec27162_8072_1_1640) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3357 A D κ H c B K g (ec27162_8072_1_2402 H B ec27162_8072_1_1559 Bool.true (nat_lit 1279) (ec27162_8072_1_2405 H B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_1564 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1526 H B) ec27162_8072_1_376) ec27162_8072_1_951 ec27162_8072_1_1217 (ec27162_8072_1_2409 H B (ec27162_8072_1_1564 H B) ec27162_8072_1_910 (nat_lit 65536) (ec27162_8072_1_2396 H B ec27162_8072_1_200 (ec27162_8072_1_1564 H B) (ec27162_8072_1_1816 H B) (ec27162_8072_1_2397 H B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_2391 H B) (ec27162_8072_1_1526 H B) ec27162_8072_1_376 ec27162_8072_1_646 ec27162_8072_1_744 (ec27162_8072_1_2398 H B ec27162_8072_1_101 (ec27162_8072_1_1526 H B) ec27162_8072_1_700 (ec27162_8072_1_2761 H B)) (ec27162_8072_1_2489 H B (nat_lit 1048576) (ec27162_8072_1_2874 H B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_8072_1_1526 H B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_1526 H B) (ec27162_8072_1_2974 A D κ H c B K g)))))

omit g in
theorem ec27162_8072_1_3369 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_1408 (ec27162_8072_1_1564 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B) (Nat.add ec27162_8072_1_1877 ec27162_8072_1_1787) ec27162_8072_1_1408 (ec27162_8072_1_1564 H B) (Nat.add ec27162_8072_1_853 ec27162_8072_1_1130) (ec27162_8072_1_571 ec27162_8072_1_221) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_2420 H B) ec27162_8072_1_416 ec27162_8072_1_1227 ec27162_8072_1_853 ec27162_8072_1_1130 (ec27162_8072_1_2416 H B ec27162_8072_1_120 ec27162_8072_1_416 ec27162_8072_1_709 (ec27162_8072_1_2860 H B)) (ec27162_8072_1_2430 H B ec27162_8072_1_1179 ec27162_8072_1_1038 (nat_lit 58) (ec27162_8072_1_2416 H B ec27162_8072_1_314 ec27162_8072_1_1179 (ec27162_8072_1_2101 H B) (ec27162_8072_1_2421 H B)))) (ec27162_8072_1_2413 H B ec27162_8072_1_221 (ec27162_8072_1_1564 H B) ec27162_8072_1_1234 (ec27162_8072_1_2765 H B)) (nat_lit 12799) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3366 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3370 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_389 (ec27162_8072_1_1576 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) (Nat.add ec27162_8072_1_1355 ec27162_8072_1_1640) ec27162_8072_1_389 (ec27162_8072_1_1576 H B) (Nat.mul (nat_lit 8246528) ec27162_8072_1_505) (Nat.mul (nat_lit 5) ec27162_8072_1_677) (ec27162_8072_1_2489 H B (nat_lit 8246528) (ec27162_8072_1_2874 H B)) (ec27162_8072_1_2409 H B (ec27162_8072_1_1526 H B) ec27162_8072_1_677 (nat_lit 5) (ec27162_8072_1_2396 H B ec27162_8072_1_101 (ec27162_8072_1_1526 H B) ec27162_8072_1_700 (ec27162_8072_1_2761 H B))) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3368 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3371 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) (Nat.add ec27162_8072_1_671 ec27162_8072_1_824) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2192 H B) ec27162_8072_1_389 (ec27162_8072_1_1576 H B) ec27162_8072_1_671 ec27162_8072_1_824 (ec27162_8072_1_2204 H B ec27162_8072_1_276 ec27162_8072_1_524 (nat_lit 8246528) (ec27162_8072_1_2195 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3298613220)) (ec27162_8072_1_2786 H B))) (ec27162_8072_1_2197 H B (ec27162_8072_1_1526 H B) ec27162_8072_1_755 (nat_lit 5) (ec27162_8072_1_2194 H B ec27162_8072_1_91 (ec27162_8072_1_1526 H B) ec27162_8072_1_615 (ec27162_8072_1_2683 H B))) (ec27162_8072_1_3370 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3372 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) (Nat.mul (Nat.succ (nat_lit 99)) ec27162_8072_1_1240) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2200 H B ec27162_8072_1_1240 Bool.true (nat_lit 99) (ec27162_8072_1_3371 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3373 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) ec27162_8072_1_1345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) (Nat.add ec27162_8072_1_1312 ec27162_8072_1_1345) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2192 H B) ec27162_8072_1_1312 ec27162_8072_1_1345 Bool.true Bool.false (ec27162_8072_1_3372 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3374 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) (Nat.add ec27162_8072_1_1312 ec27162_8072_1_1345) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3373 A D κ H c B K g (ec27162_8072_1_2200 H B ec27162_8072_1_1289 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_2192 H B) (ec27162_8072_1_1562 H B) (ec27162_8072_1_551 H B) ec27162_8072_1_921 ec27162_8072_1_894 (ec27162_8072_1_2204 H B (ec27162_8072_1_1526 H B) ec27162_8072_1_734 (nat_lit 100) (ec27162_8072_1_2195 H B ec27162_8072_1_91 (ec27162_8072_1_1526 H B) ec27162_8072_1_615 (ec27162_8072_1_2683 H B))) (ec27162_8072_1_2194 H B ec27162_8072_1_165 (ec27162_8072_1_551 H B) (ec27162_8072_1_1832 H B) (ec27162_8072_1_2193 H B)) (ec27162_8072_1_2938 H B)))

omit g in
theorem ec27162_8072_1_3375 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_8072_1_1526 H B) ec27162_8072_1_419 → False :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_8072_1_1526 H B) ec27162_8072_1_419) (ec27162_8072_1_1564 H B) ec27162_8072_1_1408 (ec27162_8072_1_189 (nat_lit 58) (ec27162_8072_1_1526 H B) ec27162_8072_1_276 (ec27162_8072_1_2974 A D κ H c B K g)) (ec27162_8072_1_3369 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3376 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_419 (ec27162_8072_1_1526 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_8072_1_1526 H B) ec27162_8072_1_419 (ec27162_8072_1_3375 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3377 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 (ec27162_8072_1_551 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) (Nat.add ec27162_8072_1_1312 ec27162_8072_1_1345) ec27162_8072_1_434 (ec27162_8072_1_551 H B) (Nat.mul (nat_lit 164930560) ec27162_8072_1_537) (ec27162_8072_1_400 ec27162_8072_1_165) (ec27162_8072_1_2197 H B ec27162_8072_1_276 ec27162_8072_1_537 (nat_lit 164930560) (ec27162_8072_1_2194 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3298613220)) (ec27162_8072_1_2786 H B))) (ec27162_8072_1_2195 H B ec27162_8072_1_165 (ec27162_8072_1_551 H B) (ec27162_8072_1_1832 H B) (ec27162_8072_1_2193 H B)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3374 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3378 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_551 H B) (ec27162_8072_1_785 H B) → @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 (ec27162_8072_1_785 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_494 (ec27162_8072_1_551 H B) (ec27162_8072_1_785 H B) (ec27162_8072_1_3377 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3379 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 (ec27162_8072_1_785 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3378 A D κ H c B K g (ec27162_8072_1_1412 H B)

omit g in
theorem ec27162_8072_1_3380 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_785 H B) (ec27162_8072_1_1815 H B) → @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 (ec27162_8072_1_1815 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_494 (ec27162_8072_1_785 H B) (ec27162_8072_1_1815 H B) (ec27162_8072_1_3379 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3381 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add ec27162_8072_1_1131 ec27162_8072_1_1170) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2732 H B ec27162_8072_1_419 (ec27162_8072_1_1526 H B) ec27162_8072_1_1131 ec27162_8072_1_1170 (ec27162_8072_1_2734 H B ec27162_8072_1_276 ec27162_8072_1_1053 (nat_lit 288230376151711744) (ec27162_8072_1_2726 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11413922895607785104400)) (ec27162_8072_1_2962 H B))) (ec27162_8072_1_2958 H B) (ec27162_8072_1_3376 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3382 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.mul (Nat.succ (nat_lit 9899)) ec27162_8072_1_1623) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2730 H B ec27162_8072_1_1623 Bool.true (nat_lit 9899) (ec27162_8072_1_3381 A D κ H c B K g)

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

@[reducible] noncomputable def ec74239_1547_1_573 :
    Nat :=
  Nat.add ec74239_1547_1_417 ec74239_1547_1_528

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


