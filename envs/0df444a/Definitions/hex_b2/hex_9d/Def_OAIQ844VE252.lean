-- Prove2me | Definitions.hex_b2.hex_9d.Def_OAIQ844VE252
-- name    : OAIQ844VE252
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:05:00.812318+00:00
-- url     : https://prove2.me/theorems/b29d6dca-783c-5fa0-abc0-99ef671f6ef7
-- title:
--   Definitions bundle OAIQ844VE252 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 322 declarations of OpenAI's Lean: 91 definitions and 231 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_238` and 51 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE236` and `OAIQ844VE237` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE264`, `OAIQ844VE266` and `OAIQ844VE268`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Definitions.hex_17.hex_d4.Def_OAIQ844VE236
import Definitions.hex_c2.hex_0b.Def_OAIQ844VE237

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

local notation "Q" => lastWeight p a.s

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_133 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_3569_1_130 B K H a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73929_3569_1_130 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_134 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_59 B K H a) B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec73929_3569_1_23 B K H a)).1 (ec73929_3569_1_34 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_141 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), And (@LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73929_3569_1_130 B K H a) → @LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_130 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_130 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec73929_3569_1_130 B K H a) B).2.2.2.2.2.2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_144

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_144

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_151 :
    Nat :=
  ec73929_3569_1_147 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_152 :
    Nat :=
  ec73929_3569_1_146 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_153 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_3569_1_152

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_155 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_162 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_31

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_163 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_3569_1_155

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_165 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_31

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_167 :
    Nat :=
  ec73929_3569_1_13 ec73929_3569_1_154

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_168 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_49

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_169 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_49

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_172 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_68

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_173 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_68

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_174 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_3569_1_173

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_175 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_86

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_176 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_86

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_180 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_98

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_181 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_98

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_182 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_107

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_183 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_107

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_188 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_114

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_190 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_114

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_194 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_121

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_195 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_121

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_199 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_127

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_200 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_127

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_204 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_136

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_205 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_136

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_206 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_139

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_207 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_139

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_208 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_3569_1_205

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_209 :
    Nat :=
  ec73929_3569_1_147 ec73929_3569_1_142

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_210 :
    Nat :=
  ec73929_3569_1_146 ec73929_3569_1_142

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_211 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_3569_1_210

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_212 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_214 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_3569_1_209

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_215 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 ec73929_3569_1_26 ec73929_3569_1_201 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_216 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_218 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_76 (ec73929_3569_1_202 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_219 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_70 (ec73929_3569_1_202 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_220 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_63 (ec73929_3569_1_202 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_221 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_77 (ec73929_3569_1_202 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_224 :
    Nat :=
  Nat.add ec73929_3569_1_151 ec73929_3569_1_153

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_226 :
    Nat :=
  ec73929_3569_1_13 ec73929_3569_1_224

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_230 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_70 (ec73929_3569_1_225 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_231 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_76 (ec73929_3569_1_225 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_232 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_77 (ec73929_3569_1_225 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_234 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_63 (ec73929_3569_1_225 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_235 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_233 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_3569_1_233 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_236 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_3569_1_233 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_238 :
    Nat :=
  Nat.add ec73929_3569_1_168 ec73929_3569_1_172

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_240 :
    Nat :=
  Nat.add ec73929_3569_1_169 ec73929_3569_1_181

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_241 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) ec73929_3569_1_22 (ec73929_3569_1_237 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_242 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_22 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_243 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_22 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_245 :
    Nat :=
  Nat.add ec73929_3569_1_188 ec73929_3569_1_162

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_246 :
    Nat :=
  Nat.add ec73929_3569_1_180 ec73929_3569_1_172

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_247 :
    Nat :=
  Nat.add ec73929_3569_1_174 ec73929_3569_1_175

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_249 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_240

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_250 :
    Nat :=
  Nat.add ec73929_3569_1_183 ec73929_3569_1_172

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_251 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_247

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_252 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_246

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_253 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_245

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_254 :
    Nat :=
  Nat.add ec73929_3569_1_155 ec73929_3569_1_204

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_255 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_250

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_256 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1151)) ec73929_3569_1_254

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_257 :
    Nat :=
  Nat.add ec73929_3569_1_176 ec73929_3569_1_200

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_258 :
    Nat :=
  Nat.add ec73929_3569_1_195 ec73929_3569_1_182

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_259 :
    Nat :=
  Nat.add ec73929_3569_1_163 ec73929_3569_1_211

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_260 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_258

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_261 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec73929_3569_1_259

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_262 :
    Nat :=
  Nat.add ec73929_3569_1_167 ec73929_3569_1_226

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_263 :
    Nat :=
  Nat.add ec73929_3569_1_204 ec73929_3569_1_199

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_264 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_263

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_266 :
    Nat :=
  Nat.add ec73929_3569_1_208 ec73929_3569_1_207

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_267 :
    Nat :=
  Nat.add ec73929_3569_1_165 ec73929_3569_1_238

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_268 :
    Nat :=
  Nat.add ec73929_3569_1_214 ec73929_3569_1_206

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_269 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_267

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_270 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_268

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_273 :
    Nat :=
  Nat.add ec73929_3569_1_257 ec73929_3569_1_190

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_274 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_273

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_276 :
    Nat :=
  Nat.add ec73929_3569_1_266 ec73929_3569_1_194

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_277 :
    Nat :=
  ec73929_3569_1_5 ec73929_3569_1_276

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_278 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 ec73929_3569_1_2 ec73929_3569_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 ec73929_3569_1_2 ec73929_3569_1_166 ec73929_3569_1_83 ec73929_3569_1_215

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_279 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_22 (ec73929_3569_1_138 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_218 B K H a ec73929_3569_1_22 (ec73929_3569_1_130 B K H a) (ec73929_3569_1_138 B K H a) (ec73929_3569_1_221 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_281 :
    Nat :=
  Nat.add ec73929_3569_1_251 ec73929_3569_1_260

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_282 :
    Nat :=
  Nat.add ec73929_3569_1_261 ec73929_3569_1_255

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_283 :
    Nat :=
  Nat.add ec73929_3569_1_252 ec73929_3569_1_262

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_285 :
    Nat :=
  Nat.add ec73929_3569_1_269 ec73929_3569_1_249

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_286 :
    Nat :=
  Nat.add ec73929_3569_1_256 ec73929_3569_1_270

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_287 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_22 (ec73929_3569_1_177 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_231 B K H a ec73929_3569_1_22 (ec73929_3569_1_110 B K H a) (ec73929_3569_1_177 B K H a) (ec73929_3569_1_232 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_288 :
    Nat :=
  Nat.add ec73929_3569_1_274 ec73929_3569_1_253

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_290 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) ec73929_3569_1_1 (ec73929_3569_1_203 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) ec73929_3569_1_1 (ec73929_3569_1_117 B) (ec73929_3569_1_203 B) (ec73929_3569_1_241 B)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_291 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_1 ec73929_3569_1_87 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_218 B K H a ec73929_3569_1_1 (ec73929_3569_1_59 B K H a) ec73929_3569_1_87 (ec73929_3569_1_279 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_292 :
    Nat :=
  Nat.add ec73929_3569_1_277 ec73929_3569_1_264

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_294 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_1 (ec73929_3569_1_36 B) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_231 B K H a ec73929_3569_1_1 (ec73929_3569_1_150 B K H a) (ec73929_3569_1_36 B) (ec73929_3569_1_287 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_298 :
    Nat :=
  Nat.add ec73929_3569_1_286 ec73929_3569_1_282

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_300 :
    Nat :=
  Nat.add ec73929_3569_1_288 ec73929_3569_1_285

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_302 :
    Nat :=
  Nat.add ec73929_3569_1_281 ec73929_3569_1_292

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_303 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_144 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_304 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_305 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_306 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_144 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_308 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_309 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_310 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_311 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_312 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_313 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_314 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_3569_1_307 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_315 :
    Nat :=
  Nat.add ec73929_3569_1_283 ec73929_3569_1_302

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_317 :
    Nat :=
  Nat.add ec73929_3569_1_298 ec73929_3569_1_300

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_318 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_142 (ec73929_3569_1_299 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_142 ec73929_3569_1_17 (ec73929_3569_1_299 B K H a) (ec73929_3569_1_305 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_319 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_166 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73929_3569_1_26 ec73929_3569_1_201 (Nat.add ec73929_3569_1_96 ec73929_3569_1_120) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_166 (nat_lit 0) (ec73929_3569_1_41 ec73929_3569_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73929_3569_1_213) (ec73929_3569_1_216 ec73929_3569_1_2 ec73929_3569_1_166 ec73929_3569_1_83 ec73929_3569_1_215) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_3569_1_213 ec73929_3569_1_96 ec73929_3569_1_120 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_3569_1_213 ec73929_3569_1_67 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_3569_1_213 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_38 (nat_lit 0) ec73929_3569_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73929_3569_1_213) (ec73929_3569_1_212 (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_3569_1_278) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_3569_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73929_3569_1_38) ec73929_3569_1_166 ec73929_3569_1_60 ec73929_3569_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_3569_1_213 ec73929_3569_1_38 ec73929_3569_1_45 (nat_lit 10000000000) (ec73929_3569_1_216 (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_3569_1_278)) (ec73929_3569_1_212 ec73929_3569_1_2 ec73929_3569_1_166 ec73929_3569_1_83 ec73929_3569_1_215) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_3569_1_166 ec73929_3569_1_38 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73929_3569_1_145)))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_320 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_166 B ec73929_3569_1_319 (ec73929_3569_1_25 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_321 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_3569_1_33) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_3569_1_92 B).1 (ec73929_3569_1_320 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_322 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_139 (ec73929_3569_1_297 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_139 ec73929_3569_1_18 (ec73929_3569_1_297 B K H a) (ec73929_3569_1_318 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_323 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) ec73929_3569_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_144 ec73929_3569_1_136) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_306 B K H a ec73929_3569_1_136 ec73929_3569_1_20 (ec73929_3569_1_296 B K H a) (ec73929_3569_1_322 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_324 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_136 (ec73929_3569_1_296 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_136 ec73929_3569_1_20 (ec73929_3569_1_296 B K H a) (ec73929_3569_1_322 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_325 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_189 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73929_3569_1_22 (ec73929_3569_1_237 B) (Nat.add ec73929_3569_1_85 ec73929_3569_1_123) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_189 B) (nat_lit 0) (ec73929_3569_1_39 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73929_3569_1_244 B)) (ec73929_3569_1_242 B (nat_lit 1) (ec73929_3569_1_189 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_290 B)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_3569_1_244 B) ec73929_3569_1_85 ec73929_3569_1_123 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_3569_1_244 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_117 B) (nat_lit 0) ec73929_3569_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_3569_1_244 B)) (ec73929_3569_1_243 B ec73929_3569_1_1 (ec73929_3569_1_117 B) (ec73929_3569_1_203 B) (ec73929_3569_1_241 B)) (ec73929_3569_1_321 B K H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_3569_1_244 B) (ec73929_3569_1_117 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73929_3569_1_189 B)) ec73929_3569_1_64 ec73929_3569_1_61 (ec73929_3569_1_242 B ec73929_3569_1_1 (ec73929_3569_1_117 B) (ec73929_3569_1_203 B) (ec73929_3569_1_241 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_3569_1_244 B) (ec73929_3569_1_189 B) ec73929_3569_1_50 (nat_lit 2) (ec73929_3569_1_243 B (nat_lit 1) (ec73929_3569_1_189 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_290 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73929_3569_1_189 B) (ec73929_3569_1_117 B) Bool.false (nat_lit 1) (nat_lit 1) (ec73929_3569_1_227 B))))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_326 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_127 (ec73929_3569_1_295 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_127 ec73929_3569_1_16 (ec73929_3569_1_295 B K H a) (ec73929_3569_1_324 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_327 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_121 (ec73929_3569_1_293 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_121 ec73929_3569_1_19 (ec73929_3569_1_293 B K H a) (ec73929_3569_1_326 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_328 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_114 (ec73929_3569_1_289 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_114 (ec73929_3569_1_191 B) (ec73929_3569_1_289 B K H a) (ec73929_3569_1_327 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_329 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_107 (ec73929_3569_1_280 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_107 ec73929_3569_1_171 (ec73929_3569_1_280 B K H a) (ec73929_3569_1_328 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_330 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_98 (ec73929_3569_1_275 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_98 (ec73929_3569_1_81 B K H a) (ec73929_3569_1_275 B K H a) (ec73929_3569_1_329 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_331 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_86 (ec73929_3569_1_271 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_86 (ec73929_3569_1_126 B) (ec73929_3569_1_271 B K H a) (ec73929_3569_1_330 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_332 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) (ec73929_3569_1_8 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_144 ec73929_3569_1_68) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_306 B K H a ec73929_3569_1_68 (ec73929_3569_1_8 B) (ec73929_3569_1_265 B K H a) (ec73929_3569_1_331 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_333 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_68 (ec73929_3569_1_265 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_68 (ec73929_3569_1_8 B) (ec73929_3569_1_265 B K H a) (ec73929_3569_1_331 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_334 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_49 (ec73929_3569_1_239 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_49 (ec73929_3569_1_137 B K H a) (ec73929_3569_1_239 B K H a) (ec73929_3569_1_333 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_335 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_31 ec73929_3569_1_170 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_31 (ec73929_3569_1_157 B K H a) ec73929_3569_1_170 (ec73929_3569_1_334 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_336 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) ec73929_3569_1_4 ec73929_3569_1_89 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_304 B K H a ec73929_3569_1_4 ec73929_3569_1_129 ec73929_3569_1_89 (ec73929_3569_1_335 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_337 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_144 ec73929_3569_1_4) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_303 B K H a ec73929_3569_1_4 ec73929_3569_1_129 ec73929_3569_1_89 (ec73929_3569_1_335 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_338 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) ec73929_3569_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_144 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_306 B K H a (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49360)) (ec73929_3569_1_336 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_339 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_144 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_303 B K H a (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49360)) (ec73929_3569_1_336 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_340 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_3569_1_129)) (Nat.mul (nat_lit 594) ec73929_3569_1_155) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_308 B K H a ec73929_3569_1_129 ec73929_3569_1_155 (nat_lit 594) (ec73929_3569_1_337 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_341 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) ec73929_3569_1_20 ec73929_3569_1_204 → @Eq.{1} Real ec73929_3569_1_20 ec73929_3569_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_155 ec73929_3569_1_204) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a ec73929_3569_1_129 ec73929_3569_1_20 ec73929_3569_1_155 ec73929_3569_1_204 (ec73929_3569_1_337 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_342 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) ec73929_3569_1_129 ec73929_3569_1_153 → @Eq.{1} Real ec73929_3569_1_129 ec73929_3569_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_151 ec73929_3569_1_153) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a ec73929_3569_1_38 ec73929_3569_1_129 ec73929_3569_1_151 ec73929_3569_1_153 (ec73929_3569_1_339 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_343 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_3569_1_17) ec73929_3569_1_211 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_3569_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_3569_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_163 ec73929_3569_1_211) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_309 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_3569_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_3569_1_17) ec73929_3569_1_163 ec73929_3569_1_211 (ec73929_3569_1_340 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_344 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add (nat_lit 0) ec73929_3569_1_152) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_314 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_38 (nat_lit 0) ec73929_3569_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_3569_1_307 B K H a)) (ec73929_3569_1_338 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_345 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add (nat_lit 0) ec73929_3569_1_152) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_344 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_346 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_3569_1_171 ec73929_3569_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_195 ec73929_3569_1_182) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a ec73929_3569_1_19 ec73929_3569_1_171 ec73929_3569_1_195 ec73929_3569_1_182 (ec73929_3569_1_303 B K H a ec73929_3569_1_121 ec73929_3569_1_19 (ec73929_3569_1_293 B K H a) (ec73929_3569_1_326 B K H a)) (ec73929_3569_1_306 B K H a ec73929_3569_1_107 ec73929_3569_1_171 (ec73929_3569_1_280 B K H a) (ec73929_3569_1_328 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_347 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_195 ec73929_3569_1_182) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_346 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec73929_3569_1_166 Bool.false (nat_lit 10000000000) (nat_lit 1) ec73929_3569_1_145)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_348 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 4121)) ec73929_3569_1_154) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_154 Bool.true (nat_lit 4121) (ec73929_3569_1_345 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_349 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_3569_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_3569_1_43 ec73929_3569_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_266 ec73929_3569_1_194) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_3569_1_43 ec73929_3569_1_18) ec73929_3569_1_19 ec73929_3569_1_266 ec73929_3569_1_194 (ec73929_3569_1_310 B K H a ec73929_3569_1_43 ec73929_3569_1_18 ec73929_3569_1_208 ec73929_3569_1_207 (ec73929_3569_1_308 B K H a ec73929_3569_1_20 ec73929_3569_1_205 (nat_lit 10) (ec73929_3569_1_303 B K H a ec73929_3569_1_136 ec73929_3569_1_20 (ec73929_3569_1_296 B K H a) (ec73929_3569_1_322 B K H a))) (ec73929_3569_1_303 B K H a ec73929_3569_1_139 ec73929_3569_1_18 (ec73929_3569_1_297 B K H a) (ec73929_3569_1_318 B K H a))) (ec73929_3569_1_306 B K H a ec73929_3569_1_121 ec73929_3569_1_19 (ec73929_3569_1_293 B K H a) (ec73929_3569_1_326 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_350 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_266 ec73929_3569_1_194) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_349 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_351 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_126 B) ec73929_3569_1_16)) (Nat.add ec73929_3569_1_176 ec73929_3569_1_200) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_310 B K H a (ec73929_3569_1_126 B) ec73929_3569_1_16 ec73929_3569_1_176 ec73929_3569_1_200 (ec73929_3569_1_303 B K H a ec73929_3569_1_86 (ec73929_3569_1_126 B) (ec73929_3569_1_271 B K H a) (ec73929_3569_1_330 B K H a)) (ec73929_3569_1_303 B K H a ec73929_3569_1_127 ec73929_3569_1_16 (ec73929_3569_1_295 B K H a) (ec73929_3569_1_324 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_352 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_3569_1_258) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_258 Bool.false (nat_lit 127) (ec73929_3569_1_347 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_353 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_167 ec73929_3569_1_226) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_167 ec73929_3569_1_226 Bool.true Bool.false (ec73929_3569_1_348 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_354 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_3569_1_276) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_276 Bool.false (nat_lit 127) (ec73929_3569_1_350 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_355 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (ec73929_3569_1_191 B) ec73929_3569_1_190 → @Eq.{1} Real (ec73929_3569_1_191 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_126 B) ec73929_3569_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_257 ec73929_3569_1_190) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_126 B) ec73929_3569_1_16) (ec73929_3569_1_191 B) ec73929_3569_1_257 ec73929_3569_1_190 (ec73929_3569_1_351 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_356 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_3569_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_3569_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_163 ec73929_3569_1_211) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_343 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_3569_1_307 B K H a) ec73929_3569_1_17 ec73929_3569_1_210 (nat_lit 256) (ec73929_3569_1_306 B K H a ec73929_3569_1_142 ec73929_3569_1_17 (ec73929_3569_1_299 B K H a) (ec73929_3569_1_305 B K H a)))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_357 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_163 ec73929_3569_1_211) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_356 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_358 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_277 ec73929_3569_1_264) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_277 ec73929_3569_1_264 Bool.false Bool.false (ec73929_3569_1_354 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_359 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 4)) ec73929_3569_1_259) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_259 Bool.false (nat_lit 4) (ec73929_3569_1_357 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_360 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_3569_1_20 ec73929_3569_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_155 ec73929_3569_1_204) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_341 B K H a (ec73929_3569_1_323 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_361 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_155 ec73929_3569_1_204) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_360 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_362 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 1151)) ec73929_3569_1_254) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_254 Bool.false (nat_lit 1151) (ec73929_3569_1_361 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_363 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_261 ec73929_3569_1_255) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_261 ec73929_3569_1_255 Bool.false Bool.false (ec73929_3569_1_359 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_364 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_256 ec73929_3569_1_270) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_256 ec73929_3569_1_270 Bool.false Bool.false (ec73929_3569_1_362 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_365 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE ec73929_3569_1_171 (ec73929_3569_1_8 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_183 ec73929_3569_1_172) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_309 B K H a ec73929_3569_1_171 (ec73929_3569_1_8 B) ec73929_3569_1_183 ec73929_3569_1_172 (ec73929_3569_1_303 B K H a ec73929_3569_1_107 ec73929_3569_1_171 (ec73929_3569_1_280 B K H a) (ec73929_3569_1_328 B K H a)) (ec73929_3569_1_332 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_366 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (ec73929_3569_1_191 B) (ec73929_3569_1_157 B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_188 ec73929_3569_1_162) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_314 B K H a (ec73929_3569_1_191 B) (ec73929_3569_1_157 B K H a) ec73929_3569_1_188 ec73929_3569_1_162 (ec73929_3569_1_303 B K H a ec73929_3569_1_114 (ec73929_3569_1_191 B) (ec73929_3569_1_289 B K H a) (ec73929_3569_1_327 B K H a)) (ec73929_3569_1_306 B K H a ec73929_3569_1_31 (ec73929_3569_1_157 B K H a) ec73929_3569_1_170 (ec73929_3569_1_334 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_367 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec73929_3569_1_81 B K H a) (ec73929_3569_1_8 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_180 ec73929_3569_1_172) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_309 B K H a (ec73929_3569_1_81 B K H a) (ec73929_3569_1_8 B) ec73929_3569_1_180 ec73929_3569_1_172 (ec73929_3569_1_303 B K H a ec73929_3569_1_98 (ec73929_3569_1_81 B K H a) (ec73929_3569_1_275 B K H a) (ec73929_3569_1_329 B K H a)) (ec73929_3569_1_332 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_368 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec73929_3569_1_137 B K H a) (ec73929_3569_1_81 B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_169 ec73929_3569_1_181) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_309 B K H a (ec73929_3569_1_137 B K H a) (ec73929_3569_1_81 B K H a) ec73929_3569_1_169 ec73929_3569_1_181 (ec73929_3569_1_303 B K H a ec73929_3569_1_49 (ec73929_3569_1_137 B K H a) (ec73929_3569_1_239 B K H a) (ec73929_3569_1_333 B K H a)) (ec73929_3569_1_306 B K H a ec73929_3569_1_98 (ec73929_3569_1_81 B K H a) (ec73929_3569_1_275 B K H a) (ec73929_3569_1_329 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_369 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_183 ec73929_3569_1_172) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_365 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73929_3569_1_166 B (ec73929_3569_1_25 B K H g) ec73929_3569_1_319)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_370 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_3569_1_126 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_3569_1_8 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_174 ec73929_3569_1_175) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_311 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_3569_1_8 B)) (ec73929_3569_1_126 B) ec73929_3569_1_174 ec73929_3569_1_175 (ec73929_3569_1_308 B K H a (ec73929_3569_1_8 B) ec73929_3569_1_173 (nat_lit 3) (ec73929_3569_1_303 B K H a ec73929_3569_1_68 (ec73929_3569_1_8 B) (ec73929_3569_1_265 B K H a) (ec73929_3569_1_331 B K H a))) (ec73929_3569_1_306 B K H a ec73929_3569_1_86 (ec73929_3569_1_126 B) (ec73929_3569_1_271 B K H a) (ec73929_3569_1_330 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_371 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_174 ec73929_3569_1_175) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_370 B K H a (ec73929_3569_1_92 B).2.1

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_372 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_3569_1_250) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_250 Bool.false (nat_lit 127) (ec73929_3569_1_369 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_373 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_3569_1_247) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_247 Bool.false (nat_lit 127) (ec73929_3569_1_371 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_374 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_307 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_137 B K H a) (ec73929_3569_1_8 B)) (Nat.add ec73929_3569_1_168 ec73929_3569_1_172) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_3569_1_307 B K H a) (ec73929_3569_1_137 B K H a) (ec73929_3569_1_8 B) ec73929_3569_1_168 ec73929_3569_1_172 (ec73929_3569_1_306 B K H a ec73929_3569_1_49 (ec73929_3569_1_137 B K H a) (ec73929_3569_1_239 B K H a) (ec73929_3569_1_333 B K H a)) (ec73929_3569_1_332 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_375 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_251 ec73929_3569_1_260) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_251 ec73929_3569_1_260 Bool.false Bool.false (ec73929_3569_1_373 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_376 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_3569_1_191 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_126 B) ec73929_3569_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_257 ec73929_3569_1_190) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_355 B K H a (ec73929_3569_1_306 B K H a ec73929_3569_1_114 (ec73929_3569_1_191 B) (ec73929_3569_1_289 B K H a) (ec73929_3569_1_327 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_377 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_257 ec73929_3569_1_190) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_376 B K H a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec73929_3569_1_189 B) (ec73929_3569_1_117 B) Bool.false (nat_lit 1) (nat_lit 2) (ec73929_3569_1_227 B) (@Eq.refl.{1} Bool Bool.true)).1 (ec73929_3569_1_321 B K H g))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_378 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_256 ec73929_3569_1_270) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_364 B K H a (ec73929_3569_1_312 B K H a ec73929_3569_1_268 Bool.false (nat_lit 127) (ec73929_3569_1_311 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_3569_1_17) ec73929_3569_1_18 ec73929_3569_1_214 ec73929_3569_1_206 (ec73929_3569_1_308 B K H a ec73929_3569_1_17 ec73929_3569_1_209 (nat_lit 10) (ec73929_3569_1_303 B K H a ec73929_3569_1_142 ec73929_3569_1_17 (ec73929_3569_1_299 B K H a) (ec73929_3569_1_305 B K H a))) (ec73929_3569_1_306 B K H a ec73929_3569_1_139 ec73929_3569_1_18 (ec73929_3569_1_297 B K H a) (ec73929_3569_1_318 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_379 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_3569_1_129 ec73929_3569_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_151 ec73929_3569_1_153) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_342 B K H a (ec73929_3569_1_306 B K H a ec73929_3569_1_4 ec73929_3569_1_129 ec73929_3569_1_89 (ec73929_3569_1_335 B K H a))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_380 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_151 ec73929_3569_1_153) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_379 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_3569_1_129 ec73929_3569_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_381 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_3569_1_273) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_273 Bool.false (nat_lit 127) (ec73929_3569_1_377 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_382 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_286 ec73929_3569_1_282) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_286 ec73929_3569_1_282 Bool.false Bool.false (ec73929_3569_1_378 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_383 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ (nat_lit 4121)) ec73929_3569_1_224) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a ec73929_3569_1_224 Bool.false (nat_lit 4121) (ec73929_3569_1_380 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_384 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_274 ec73929_3569_1_253) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_274 ec73929_3569_1_253 Bool.false Bool.true (ec73929_3569_1_381 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_385 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_277 ec73929_3569_1_264) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_358 B K H a (ec73929_3569_1_312 B K H a ec73929_3569_1_263 Bool.false (nat_lit 127) (ec73929_3569_1_311 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_20) ec73929_3569_1_16 ec73929_3569_1_204 ec73929_3569_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_3569_1_307 B K H a) ec73929_3569_1_20 ec73929_3569_1_204 (ec73929_3569_1_323 B K H a)) (ec73929_3569_1_306 B K H a ec73929_3569_1_127 ec73929_3569_1_16 (ec73929_3569_1_295 B K H a) (ec73929_3569_1_324 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2))))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_386 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_3569_1_157 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_137 B K H a) (ec73929_3569_1_8 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_165 ec73929_3569_1_238) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_3569_1_307 B K H a) (ec73929_3569_1_157 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_137 B K H a) (ec73929_3569_1_8 B)) ec73929_3569_1_165 ec73929_3569_1_238 (ec73929_3569_1_303 B K H a ec73929_3569_1_31 (ec73929_3569_1_157 B K H a) ec73929_3569_1_170 (ec73929_3569_1_334 B K H a)) (ec73929_3569_1_374 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_387 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_251 ec73929_3569_1_260) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_375 B K H a (ec73929_3569_1_352 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_388 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_281 ec73929_3569_1_292) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_281 ec73929_3569_1_292 Bool.false Bool.false (ec73929_3569_1_387 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_389 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_261 ec73929_3569_1_255) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_363 B K H a (ec73929_3569_1_372 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_390 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_167 ec73929_3569_1_226) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_353 B K H a (ec73929_3569_1_383 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_391 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_286 ec73929_3569_1_282) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_382 B K H a (ec73929_3569_1_389 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_392 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_281 ec73929_3569_1_292) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_388 B K H a (ec73929_3569_1_385 B K H a)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_393 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) ec73929_3569_1_300 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add ec73929_3569_1_298 ec73929_3569_1_300) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_313 B K H a ec73929_3569_1_298 ec73929_3569_1_300 Bool.false Bool.true (ec73929_3569_1_391 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_394 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_220 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_396 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_22 (ec73929_3569_1_138 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_279 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_398 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_221 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_400 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_3569_1_233 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_235 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_402 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), And (@LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73929_3569_1_130 B K H a) → @LE.le.{0} Real Real.instLE (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_130 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_130 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_141 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_403 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_189 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_325 B K H g

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_406 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_234 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_407 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_3569_1_130 B K H a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_130 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_133 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_408 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_232 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_409 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_313 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_413 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (ec73929_3569_1_59 B K H a) ec73929_3569_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_59 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_38)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_106 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_415 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_219 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_416 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_1 (ec73929_3569_1_36 B) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_294 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_417 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) ec73929_3569_1_1 ec73929_3569_1_87 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_291 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_418 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_230 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_419 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_307 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_312 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_421 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_134 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_422 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) ec73929_3569_1_22 (ec73929_3569_1_177 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_287 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_424 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_3569_1_233 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_236 B K H a

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_425 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B)) → @LT.lt.{0} Real Real.instLT (ec73929_3569_1_185 B) (ec73929_3569_1_401 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73929_3569_1_401 B K H a) (ec73929_3569_1_185 B) h

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_426 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_401 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_189 B) (ec73929_3569_1_401 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_189 B) (ec73929_3569_1_403 B K H g)) (ec73929_3569_1_425 B K H a h)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_427 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B)) → False :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 49360) ec73929_3569_1_144 (ec73929_3569_1_301 B K H a) (Nat.add ec73929_3569_1_315 ec73929_3569_1_317) (ec73929_3569_1_409 B K H a ec73929_3569_1_315 ec73929_3569_1_317 Bool.true Bool.true (ec73929_3569_1_409 B K H a ec73929_3569_1_283 ec73929_3569_1_302 Bool.true Bool.false (ec73929_3569_1_409 B K H a ec73929_3569_1_252 ec73929_3569_1_262 Bool.false Bool.true (ec73929_3569_1_419 B K H a ec73929_3569_1_246 Bool.false (nat_lit 127) (ec73929_3569_1_367 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec73929_3569_1_423 B K H a) B (ec73929_3569_1_34 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73929_3569_1_423 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_3569_1_423 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec73929_3569_1_397 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true B (ec73929_3569_1_423 B K H a)).2.2.2.2.2.1 (ec73929_3569_1_421 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_225 B K H a) (Nat.add ec73929_3569_1_91 ec73929_3569_1_192) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_397 B K H a) (nat_lit 0) ec73929_3569_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73929_3569_1_414 B K H a)) (ec73929_3569_1_418 B K H a ec73929_3569_1_22 (ec73929_3569_1_397 B K H a) (ec73929_3569_1_412 B K H a) (ec73929_3569_1_408 B K H a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec73929_3569_1_424 B K H a ec73929_3569_1_91 ec73929_3569_1_192 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_3569_1_414 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (nat_lit 0) ec73929_3569_1_73 (ec73929_3569_1_400 B K H a) (ec73929_3569_1_406 B K H a (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_416 B K H a)) (ec73929_3569_1_320 B K H g)) (ec73929_3569_1_424 B K H a ec73929_3569_1_103 ec73929_3569_1_164 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_3569_1_414 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_401 B K H a) (nat_lit 0) ec73929_3569_1_82 (ec73929_3569_1_400 B K H a) (ec73929_3569_1_406 B K H a ec73929_3569_1_1 (ec73929_3569_1_401 B K H a) (ec73929_3569_1_36 B) (ec73929_3569_1_422 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_3569_1_401 B K H a) (ec73929_3569_1_426 B K H a g h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_3569_1_414 B K H a) (ec73929_3569_1_401 B K H a) (ec73929_3569_1_410 B K H a) ec73929_3569_1_88 ec73929_3569_1_135 (ec73929_3569_1_418 B K H a ec73929_3569_1_1 (ec73929_3569_1_401 B K H a) (ec73929_3569_1_36 B) (ec73929_3569_1_422 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_3569_1_414 B K H a) (ec73929_3569_1_397 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) ec73929_3569_1_99 ec73929_3569_1_62 (ec73929_3569_1_406 B K H a ec73929_3569_1_22 (ec73929_3569_1_397 B K H a) (ec73929_3569_1_412 B K H a) (ec73929_3569_1_408 B K H a)) (ec73929_3569_1_418 B K H a (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_416 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist B (ec73929_3569_1_405 B K H a) (ec73929_3569_1_411 B K H a) (ec73929_3569_1_401 B K H a) (ec73929_3569_1_410 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec73929_3569_1_57 B (ec73929_3569_1_405 B K H a)) (ec73929_3569_1_401 B K H a) (ec73929_3569_1_395 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge B (ec73929_3569_1_405 B K H a) (ec73929_3569_1_104 B) (ec73929_3569_1_404 B K H a) (ec73929_3569_1_395 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B) (ec73929_3569_1_407 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL B ec73929_3569_1_38 (ec73929_3569_1_404 B K H a) (ec73929_3569_1_404 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec73929_3569_1_404 B K H a)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73929_3569_1_405 B K H a) B (ec73929_3569_1_404 B K H a) (ec73929_3569_1_104 B) (ec73929_3569_1_395 B K H a) (ec73929_3569_1_407 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR B (ec73929_3569_1_404 B K H a) ec73929_3569_1_38 (ec73929_3569_1_404 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec73929_3569_1_404 B K H a))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add B (ec73929_3569_1_423 B K H a) ec73929_3569_1_48 (ec73929_3569_1_397 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73929_3569_1_397 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg B ec73929_3569_1_38 B (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec73929_3569_1_104 B) B (ec73929_3569_1_104 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge B ec73929_3569_1_38 (ec73929_3569_1_104 B) ec73929_3569_1_38 (ec73929_3569_1_104 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec73929_3569_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec73929_3569_1_104 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B)))) (ec73929_3569_1_413 B K H a))))))))))) (ec73929_3569_1_390 B K H a)) (ec73929_3569_1_392 B K H a)) (ec73929_3569_1_393 B K H a g (ec73929_3569_1_409 B K H a ec73929_3569_1_288 ec73929_3569_1_285 Bool.true Bool.false (ec73929_3569_1_384 B K H a g (ec73929_3569_1_419 B K H a ec73929_3569_1_245 Bool.true (nat_lit 127) (ec73929_3569_1_366 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec73929_3569_1_189 B) (ec73929_3569_1_401 B K H a) (ec73929_3569_1_425 B K H a h) (ec73929_3569_1_403 B K H g))))) (ec73929_3569_1_409 B K H a ec73929_3569_1_269 ec73929_3569_1_249 Bool.false Bool.false (ec73929_3569_1_419 B K H a ec73929_3569_1_267 Bool.false (nat_lit 127) (ec73929_3569_1_386 B K H a ((ec73929_3569_1_402 B K H a).2.2.2.2.1 (ec73929_3569_1_426 B K H a g h)))) (ec73929_3569_1_419 B K H a ec73929_3569_1_240 Bool.false (nat_lit 127) (ec73929_3569_1_368 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec73929_3569_1_405 B K H a) (ec73929_3569_1_423 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73929_3569_1_405 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_3569_1_405 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec73929_3569_1_401 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_3569_1_405 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_3569_1_401 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec73929_3569_1_402 B K H a).1 (ec73929_3569_1_421 B K H a)) (ec73929_3569_1_426 B K H a g h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec73929_3569_1_53 (ec73929_3569_1_202 B K H a) (Nat.add ec73929_3569_1_161 ec73929_3569_1_84) (ec73929_3569_1_405 B K H a) (ec73929_3569_1_423 B K H a) ec73929_3569_1_99 ec73929_3569_1_88 (ec73929_3569_1_394 B K H a ec73929_3569_1_22 (ec73929_3569_1_405 B K H a) (ec73929_3569_1_420 B K H a) (ec73929_3569_1_398 B K H a)) (ec73929_3569_1_415 B K H a ec73929_3569_1_1 (ec73929_3569_1_423 B K H a) ec73929_3569_1_87 (ec73929_3569_1_396 B K H a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_3569_1_399 B K H a) ec73929_3569_1_161 ec73929_3569_1_84 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_3569_1_399 B K H a) (ec73929_3569_1_405 B K H a) (ec73929_3569_1_411 B K H a) ec73929_3569_1_102 ec73929_3569_1_128 (ec73929_3569_1_415 B K H a ec73929_3569_1_22 (ec73929_3569_1_405 B K H a) (ec73929_3569_1_420 B K H a) (ec73929_3569_1_398 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_3569_1_399 B K H a) (ec73929_3569_1_423 B K H a) ec73929_3569_1_48 ec73929_3569_1_82 ec73929_3569_1_62 (ec73929_3569_1_394 B K H a ec73929_3569_1_1 (ec73929_3569_1_423 B K H a) ec73929_3569_1_87 (ec73929_3569_1_396 B K H a)) (ec73929_3569_1_415 B K H a (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_417 B K H a))) (ec73929_3569_1_413 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_3569_1_399 B K H a) ec73929_3569_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_73 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_3569_1_399 B K H a) ec73929_3569_1_38 ec73929_3569_1_73 (ec73929_3569_1_394 B K H a (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_3569_1_417 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73929_3569_1_399 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90 (Nat.add (nat_lit 0) ec73929_3569_1_27) ec73929_3569_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_12 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90 (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec73929_3569_1_112) ec73929_3569_1_113 (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_3569_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_3569_1_38 (nat_lit 0) ec73929_3569_1_27 ec73929_3569_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90 (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec73929_3569_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_428 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B)) (ec73929_3569_1_427 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_429 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec73929_3569_1_9) (ec73929_3569_1_150 B K H a) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec73929_3569_1_9) (ec73929_3569_1_185 B) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @mul_le_mul_of_nonneg_right.{0} Real ec73929_3569_1_9 (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) ec73929_3569_1_10 (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p)) (ec73929_3569_1_150 B K H a) (ec73929_3569_1_185 B) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec73929_3569_1_428 B K H a g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_430 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_3569_1_10) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec73929_3569_1_9) (ec73929_3569_1_150 B K H a) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec73929_3569_1_9) (ec73929_3569_1_185 B) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (ec73929_3569_1_46 B K H a p))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_3569_1_429 B K H a p g (@Nat.cast_nonneg.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (ec73929_3569_1_46 B K H a p))

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_431 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec73929_3569_1_184 B K H a p) (ec73929_3569_1_223 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec73929_3569_1_184 B K H a p) (ec73929_3569_1_223 B K H a p)) (@LE.le.{0} Real Real.instLE (ec73929_3569_1_197 B K H a p) (ec73929_3569_1_223 B K H a p)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec73929_3569_1_184 B K H a p) (ec73929_3569_1_223 B K H a p)) (@LE.le.{0} Real Real.instLE (ec73929_3569_1_197 B K H a p) (ec73929_3569_1_223 B K H a p))) (@ec73929_3569_1_11 (ec73929_3569_1_196 B K H a p) (ec73929_3569_1_197 B K H a p) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec73929_3569_1_223 B K H a p)) (@Eq.symm.{1} Real (ec73929_3569_1_197 B K H a p) (ec73929_3569_1_196 B K H a p) (ec73929_3569_1_6 (ec73929_3569_1_130 B K H a) B (ec73929_3569_1_79 B K H a p))))) (ec73929_3569_1_430 B K H a p g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_432 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_28 p) (@ec73929_3569_1_40 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_3569_1_223 B K H a p) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ @OAI.NumberTheory.ABC.Witt.Deg.mono.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_28 p) (ec73929_3569_1_184 B K H a p) (ec73929_3569_1_223 B K H a p) (@ec73929_3569_1_40 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) f (@OAI.NumberTheory.ABC.Witt.Deg.to_energy.{0, 0} p (ec73929_3569_1_23 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) (ec73929_3569_1_116 B K H a p) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.nz B K H a) f hf) (ec73929_3569_1_431 B K H a p g)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_433 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.ABC.Witt.WEnergy.{0, 0} p (ec73929_3569_1_23 B K H a) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ZMod.commRing p) (@ec73929_3569_1_40 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_3569_1_316 B K H a p ec_h0 i)) → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@ec73929_3569_1_40 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_3569_1_223 B K H a p) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) ↦ @MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.waeval.{0, 0, 0} p (ec73929_3569_1_23 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod.commRing p) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid))) (ec73929_3569_1_316 B K H a p ec_h0)) f) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ @OAI.NumberTheory.ABC.Witt.Deg.waeval_energy.{0, 0, 0, 0} p (ec73929_3569_1_23 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ZMod p) (ZMod.commRing p) (ZMod.commRing p) (@ec73929_3569_1_40 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_3569_1_223 B K H a p) (ec73929_3569_1_95 p ec_h0) f (ec73929_3569_1_316 B K H a p ec_h0) (ec73929_3569_1_432 B K H a p ec_h0 g f hf)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_434 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@ec73929_3569_1_40 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_3569_1_223 B K H a p) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) ↦ @MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.waeval.{0, 0, 0} p (ec73929_3569_1_23 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (@MvPolynomial.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod.commRing p) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ec73929_3569_1_95 p ec_h0) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddCommMonoid))) (ec73929_3569_1_316 B K H a p ec_h0)) f) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ ec73929_3569_1_433 B K H a p ec_h0 g f hf fun (x : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.ABC.Witt.WEnergy.expandW.{0, 0} p (ec73929_3569_1_23 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) (ZMod.charP p) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.input B K H a p ec_h0 x)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma cost {r : ℝ} (h : Deg (scaledWt p a.size) (r * Q) f) :
    DegreeEnergyBounds (K * r + B) (B ^ 3 / 2) (a.pull f) := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.mk (ec73929_3569_1_23 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_3569_1_115 B K r) (ec73929_3569_1_185 B) (@DFunLike.coe (@AlgHom (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_193 B K H a p ec_h0) (ec73929_3569_1_187 B K H a p ec_h0) (ec73929_3569_1_229 B K H a p ec_h0) (ec73929_3569_1_228 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (fun (x : @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (@AlgHom.funLike (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_3569_1_23 B K H a) (ZMod p) (ec73929_3569_1_71 p ec_h0)) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_193 B K H a p ec_h0) (ec73929_3569_1_187 B K H a p ec_h0) (ec73929_3569_1_229 B K H a p ec_h0) (ec73929_3569_1_228 B K H a p ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) f) (@OAI.NumberTheory.ABC.Witt.Deg.waeval_scaled p (ec73929_3569_1_23 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Prod (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ZMod p) (ZMod.commRing p) (ZMod.commRing p) (ec73929_3569_1_156 B K H a) (@ec73929_3569_1_42 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_3569_1_160 B K H a p r) (ec73929_3569_1_95 p ec_h0) f (ec73929_3569_1_316 B K H a p ec_h0) (@Eq.mpr (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_186 B K H a p) (ec73929_3569_1_160 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_160 B K H a p r) f) (@id (@Eq Prop (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_186 B K H a p) (ec73929_3569_1_160 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_160 B K H a p r) f)) (@congrArg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a)) → Real) Prop (ec73929_3569_1_186 B K H a p) (ec73929_3569_1_284 B K H a p) (fun (_a : Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a)) → Real) ↦ @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) _a (ec73929_3569_1_160 B K H a p r) f) (@_root_.funext (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (fun (x : Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) ↦ Real) (ec73929_3569_1_186 B K H a p) (ec73929_3569_1_284 B K H a p) fun (x : Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) ↦ @of_eq_true (@Eq Real (ec73929_3569_1_436 B K H a p x) (ec73929_3569_1_444 B K H a p x)) (@Eq.trans Prop (@Eq Real (ec73929_3569_1_436 B K H a p x) (ec73929_3569_1_444 B K H a p x)) (@Eq Real (ec73929_3569_1_445 B K H a p x) (ec73929_3569_1_444 B K H a p x)) True (@congrFun' Real Prop (@Eq Real (ec73929_3569_1_436 B K H a p x)) (@Eq Real (ec73929_3569_1_445 B K H a p x)) (@congrArg Real (Real → Prop) (ec73929_3569_1_436 B K H a p x) (ec73929_3569_1_445 B K H a p x) (@Eq Real) (@Eq.trans Real (ec73929_3569_1_54 (ec73929_3569_1_44 (ec73929_3569_1_439 B K H a x) ec73929_3569_1_38) (ec73929_3569_1_435 B K H a p x)) (ec73929_3569_1_443 B K H a p x (ec73929_3569_1_437 B K H a p x)) (ec73929_3569_1_445 B K H a p x) (ec73929_3569_1_66 (ec73929_3569_1_439 B K H a x) ec73929_3569_1_38 (ec73929_3569_1_435 B K H a p x)) (@congr Real Real (ec73929_3569_1_443 B K H a p x) (ec73929_3569_1_442 B K H a p x) (ec73929_3569_1_437 B K H a p x) (ec73929_3569_1_435 B K H a p x) (@congrArg Real (Real → Real) (ec73929_3569_1_440 B K H a p x) (ec73929_3569_1_441 B K H a p x) ec73929_3569_1_44 (ec73929_3569_1_21 K (ec73929_3569_1_438 B K H a x) (ec73929_3569_1_435 B K H a p x))) (@one_mul Real (@MulZeroOneClass.toMulOneClass Real (@instMulZeroOneClassOfSemiring Real Real.semiring)) (ec73929_3569_1_435 B K H a p x))))) (ec73929_3569_1_444 B K H a p x)) (@eq_self Real (ec73929_3569_1_445 B K H a p x)))))) (@Eq.mpr (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_160 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_198 B K H a p r) f) (@id (@Eq Prop (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_160 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_198 B K H a p r) f)) (@ec73929_3569_1_11 (ec73929_3569_1_160 B K H a p r) (ec73929_3569_1_198 B K H a p r) (fun (_a : Real) ↦ @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) _a f) (ec73929_3569_1_66 (ec73929_3569_1_72 K r) B (ec73929_3569_1_79 B K H a p)))) (@Eq.mpr (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_198 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_44 (ec73929_3569_1_148 B K H a p r) (ec73929_3569_1_116 B K H a p)) f) (@id (@Eq Prop (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_198 B K H a p r) f) (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_44 (ec73929_3569_1_148 B K H a p r) (ec73929_3569_1_116 B K H a p)) f)) (@ec73929_3569_1_11 (ec73929_3569_1_69 (ec73929_3569_1_80 K r) (ec73929_3569_1_79 B K H a p)) (ec73929_3569_1_148 B K H a p r) (fun (_a : Real) ↦ @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_284 B K H a p) (ec73929_3569_1_44 _a (ec73929_3569_1_116 B K H a p)) f) (ec73929_3569_1_21 K r (ec73929_3569_1_79 B K H a p)))) (@OAI.NumberTheory.ABC.Witt.Deg.add_weight (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_56 K (ec73929_3569_1_118 B K H a p r)) (ec73929_3569_1_116 B K H a p) (ec73929_3569_1_248 B K H a p) (ec73929_3569_1_100 B K H a p) f (@OAI.NumberTheory.ABC.Witt.Deg.scaled (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) (ZMod p) (ec73929_3569_1_71 p ec_h0) (ec73929_3569_1_118 B K H a p r) (ec73929_3569_1_119 B K H a p) f h K (@LT.lt.le Real Real.instPreorder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) K (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Kpos B K H g))) hf)))) fun (i : Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.ABC.Witt.Deg.expandW p (ec73929_3569_1_447 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) (ec73929_3569_1_453 B K H a i) (@DFunLike.coe (@RingHom (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W p (ec73929_3569_1_447 B K H a) (ZMod p)) (ec73929_3569_1_451 B K H a p ec_h0)) (ec73929_3569_1_446 B K H a) (ec73929_3569_1_452 B K H a p ec_h0)) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (fun (x : @MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) ↦ @MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W p (ec73929_3569_1_447 B K H a) (ZMod p)) (ec73929_3569_1_451 B K H a p ec_h0)) (@RingHom.instFunLike (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W p (ec73929_3569_1_447 B K H a) (ZMod p)) (ec73929_3569_1_451 B K H a p ec_h0)) (ec73929_3569_1_446 B K H a) (ec73929_3569_1_452 B K H a p ec_h0)) (@MvPolynomial.map Int (OAI.NumberTheory.ABC.Witt.W p (ec73929_3569_1_447 B K H a) (ZMod p)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring (ec73929_3569_1_451 B K H a p ec_h0) (ec73929_3569_1_450 B K H a p ec_h0)) (ec73929_3569_1_449 B K H a i)) (@OAI.NumberTheory.ABC.Witt.Deg.map (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int (OAI.NumberTheory.ABC.Witt.W p (ec73929_3569_1_447 B K H a) (ZMod p)) Int.instCommSemiring (ec73929_3569_1_451 B K H a p ec_h0) (ec73929_3569_1_453 B K H a i) (ec73929_3569_1_448 B K H a) (ec73929_3569_1_449 B K H a i) (@OAI.NumberTheory.ABC.Witt.Deg.mono (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring (ec73929_3569_1_7 (@MvPolynomial.totalDegree Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring (ec73929_3569_1_449 B K H a i))) (ec73929_3569_1_453 B K H a i) (ec73929_3569_1_448 B K H a) (ec73929_3569_1_449 B K H a i) (@OAI.NumberTheory.ABC.Witt.Deg.total (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring (ec73929_3569_1_449 B K H a i)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.degree_code B K H a g i)) (ec73929_3569_1_450 B K H a p ec_h0))) (ec73929_3569_1_434 B K H a p ec_h0 g f hf)))

end

omit g [Fact p.Prime] in
theorem ec73929_4902_1_708 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec73929_4902_1_703 B K H a) c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_703 B K H a) b) d :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_36 (ec73929_4902_1_703 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_718 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b b' c : Real}, @Eq.{1} Real (ec73929_4902_1_103 B K H a) (ec73929_4902_1_703 B K H a) → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_703 B K H a) b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_103 B K H a) b) c :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_16 (ec73929_4902_1_103 B K H a) (ec73929_4902_1_703 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_851 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_848 B K H a) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_848 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_30 (ec73929_4902_1_848 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_853 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_847 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_847 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_23 (ec73929_4902_1_847 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_932 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_4902_1_103 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_619 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_45 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_103 B K H a) ec73929_4902_1_247 ec73929_4902_1_291 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_619 B K H a) (ec73929_4902_1_619 B K H a)) (@Eq.{1} Real (ec73929_4902_1_619 B K H a) (ec73929_4902_1_619 B K H a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_619 B K H a) (ec73929_4902_1_619 B K H a)) (@Eq.{1} Real (ec73929_4902_1_619 B K H a) (ec73929_4902_1_619 B K H a))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_619 B K H a) (ec73929_4902_1_545 B K H a _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_619 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_992 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real K (ec73929_4902_1_692 K) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_814 B K H a) (ec73929_4902_1_692 K)) (ec73929_4902_1_848 B K H a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_541 B K H a) K) (ec73929_4902_1_848 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_12 (ec73929_4902_1_541 B K H a) (ec73929_4902_1_814 B K H a) K (ec73929_4902_1_692 K) (ec73929_4902_1_848 B K H a) (@ec73929_4902_1_718 B K H a (ec73929_4902_1_451 B) (ec73929_4902_1_740 B) (ec73929_4902_1_814 B K H a) (ec73929_4902_1_932 B K H a) (@ec73929_4902_1_551 (ec73929_4902_1_329 B) (ec73929_4902_1_690 B) (ec73929_4902_1_740 B) ec73929_4902_1_437 (ec73929_4902_1_960 B) (@ec73929_4902_1_519 (ec73929_4902_1_690 B) (ec73929_4902_1_740 B) (ec73929_4902_1_740 B) (ec73929_4902_1_946 B) (@ec73929_4902_1_397 (ec73929_4902_1_740 B) (ec73929_4902_1_740 B) ec73929_4902_1_243 (ec73929_4902_1_740 B) (@ec73929_4902_1_298 (ec73929_4902_1_660 B) ec73929_4902_1_243 (ec73929_4902_1_660 B) ec73929_4902_1_243 (ec73929_4902_1_740 B) (ec73929_4902_1_832 B) ec73929_4902_1_292 (ec73929_4902_1_745 B)) (ec73929_4902_1_747 B) (ec73929_4902_1_745 B)))) (@ec73929_4902_1_708 B K H a (ec73929_4902_1_740 B) (ec73929_4902_1_736 B) (ec73929_4902_1_814 B K H a) (@ec73929_4902_1_43 (ec73929_4902_1_660 B) ec73929_4902_1_243 (ec73929_4902_1_652 B) ec73929_4902_1_243 (@ec73929_4902_1_357 B ec73929_4902_1_249 ec73929_4902_1_245 ec73929_4902_1_195 ec73929_4902_1_804) ec73929_4902_1_38) (@ec73929_4902_1_309 (ec73929_4902_1_736 B) (ec73929_4902_1_736 B) (ec73929_4902_1_619 B K H a) (ec73929_4902_1_1 (ec73929_4902_1_736 B)))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_999 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_814 B K H a) (ec73929_4902_1_692 K)) (ec73929_4902_1_848 B K H a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_541 B K H a) K) (ec73929_4902_1_848 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_992 B K H a (ec73929_4902_1_930 K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1011 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) K (ec73929_4902_1_412 B K H a)) (ec73929_4902_1_847 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_12 K (ec73929_4902_1_692 K) (ec73929_4902_1_412 B K H a) (ec73929_4902_1_815 B K H a) (ec73929_4902_1_847 B K H a) (ec73929_4902_1_930 K) (@ec73929_4902_1_718 B K H a (ec73929_4902_1_312 B) (ec73929_4902_1_741 B) (ec73929_4902_1_815 B K H a) (ec73929_4902_1_932 B K H a) (@ec73929_4902_1_551 B (ec73929_4902_1_688 B) (ec73929_4902_1_741 B) ec73929_4902_1_437 (ec73929_4902_1_929 B) (@ec73929_4902_1_519 (ec73929_4902_1_688 B) (ec73929_4902_1_741 B) (ec73929_4902_1_741 B) (ec73929_4902_1_947 B) (@ec73929_4902_1_397 (ec73929_4902_1_741 B) (ec73929_4902_1_741 B) ec73929_4902_1_243 (ec73929_4902_1_741 B) (@ec73929_4902_1_298 (ec73929_4902_1_661 B) ec73929_4902_1_243 (ec73929_4902_1_661 B) ec73929_4902_1_243 (ec73929_4902_1_741 B) (ec73929_4902_1_833 B) ec73929_4902_1_292 (ec73929_4902_1_746 B)) (ec73929_4902_1_744 B) (ec73929_4902_1_746 B)))) (@ec73929_4902_1_708 B K H a (ec73929_4902_1_741 B) (ec73929_4902_1_735 B) (ec73929_4902_1_815 B K H a) (@ec73929_4902_1_43 (ec73929_4902_1_661 B) ec73929_4902_1_243 (ec73929_4902_1_655 B) ec73929_4902_1_243 (@ec73929_4902_1_357 B ec73929_4902_1_247 ec73929_4902_1_245 ec73929_4902_1_195 ec73929_4902_1_804) ec73929_4902_1_38) (@ec73929_4902_1_309 (ec73929_4902_1_735 B) (ec73929_4902_1_735 B) (ec73929_4902_1_619 B K H a) (ec73929_4902_1_1 (ec73929_4902_1_735 B))))) (@ec73929_4902_1_651 K (ec73929_4902_1_815 B K H a) (ec73929_4902_1_847 B K H a) ec73929_4902_1_243 (ec73929_4902_1_847 B K H a) (@ec73929_4902_1_609 K (ec73929_4902_1_619 B K H a) (ec73929_4902_1_735 B) (ec73929_4902_1_748 B K H a) (ec73929_4902_1_789 B K) (ec73929_4902_1_847 B K H a) (@ec73929_4902_1_297 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_619 B K H a) K ec73929_4902_1_247 (ec73929_4902_1_498 (ec73929_4902_1_103 B K H a) ec73929_4902_1_247 ec73929_4902_1_792)) (@ec73929_4902_1_609 K (ec73929_4902_1_655 B) ec73929_4902_1_243 (ec73929_4902_1_758 B K) ec73929_4902_1_243 (ec73929_4902_1_789 B K) (@ec73929_4902_1_297 (ec73929_4902_1_655 B) (ec73929_4902_1_655 B) K ec73929_4902_1_247 (@ec73929_4902_1_300 ec73929_4902_1_195 ec73929_4902_1_195 (ec73929_4902_1_333 B) ec73929_4902_1_247 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_4902_1_389 ec73929_4902_1_195) (Int.negOfNat (nat_lit 1)) ec73929_4902_1_118 (@ec73929_4902_1_391 ec73929_4902_1_245 ec73929_4902_1_195 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73929_4902_1_360 ec73929_4902_1_456 ec73929_4902_1_198 ec73929_4902_1_59)))) (ec73929_4902_1_604 K) (ec73929_4902_1_23 (ec73929_4902_1_789 B K))) (@ec73929_4902_1_309 (ec73929_4902_1_789 B K) (ec73929_4902_1_789 B K) (ec73929_4902_1_748 B K H a) (ec73929_4902_1_1 (ec73929_4902_1_789 B K)))) (ec73929_4902_1_22 (ec73929_4902_1_815 B K H a)) (ec73929_4902_1_853 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1021 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real B (ec73929_4902_1_688 B) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_847 B K H a) (ec73929_4902_1_688 B)) (ec73929_4902_1_882 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_481 B K H a) B) (ec73929_4902_1_882 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_20 (ec73929_4902_1_481 B K H a) (ec73929_4902_1_847 B K H a) B (ec73929_4902_1_688 B) (ec73929_4902_1_882 B K H a) (ec73929_4902_1_1011 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1032 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_847 B K H a) (ec73929_4902_1_688 B)) (ec73929_4902_1_882 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_481 B K H a) B) (ec73929_4902_1_882 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1021 B K H a (ec73929_4902_1_929 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1048 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_481 B K H a) B) (ec73929_4902_1_882 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1032 B K H a (@ec73929_4902_1_30 (ec73929_4902_1_847 B K H a) ec73929_4902_1_243 (ec73929_4902_1_847 B K H a) (ec73929_4902_1_572 B) (ec73929_4902_1_853 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1054 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_541 B K H a) K) (ec73929_4902_1_848 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_999 B K H a (@ec73929_4902_1_34 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_736 B) (ec73929_4902_1_692 K) (ec73929_4902_1_784 B K H a) (ec73929_4902_1_788 B K) (ec73929_4902_1_848 B K H a) (@ec73929_4902_1_26 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_571 K) ec73929_4902_1_243 (ec73929_4902_1_748 B K H a) ec73929_4902_1_243 (ec73929_4902_1_784 B K H a) (@ec73929_4902_1_4 (ec73929_4902_1_619 B K H a) ec73929_4902_1_245 (ec73929_4902_1_619 B K H a) K ec73929_4902_1_247 (ec73929_4902_1_496 (ec73929_4902_1_103 B K H a) ec73929_4902_1_247 ec73929_4902_1_792)) (ec73929_4902_1_11 (ec73929_4902_1_619 B K H a)) (ec73929_4902_1_23 (ec73929_4902_1_784 B K H a))) (@ec73929_4902_1_34 (ec73929_4902_1_652 B) ec73929_4902_1_243 (ec73929_4902_1_692 K) (ec73929_4902_1_788 B K) ec73929_4902_1_243 (ec73929_4902_1_788 B K) (@ec73929_4902_1_26 (ec73929_4902_1_652 B) (ec73929_4902_1_571 K) ec73929_4902_1_243 (ec73929_4902_1_759 B K) ec73929_4902_1_243 (ec73929_4902_1_788 B K) (@ec73929_4902_1_4 (ec73929_4902_1_652 B) ec73929_4902_1_245 (ec73929_4902_1_652 B) K ec73929_4902_1_247 (@ec73929_4902_1_44 ec73929_4902_1_195 ec73929_4902_1_245 ec73929_4902_1_195 (ec73929_4902_1_333 B) ec73929_4902_1_249 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_4902_1_273 ec73929_4902_1_195 ec73929_4902_1_245) (Int.negOfNat (nat_lit 1)) ec73929_4902_1_118 (@ec73929_4902_1_391 ec73929_4902_1_195 ec73929_4902_1_245 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73929_4902_1_360 ec73929_4902_1_198 ec73929_4902_1_456 ec73929_4902_1_59)))) (ec73929_4902_1_11 (ec73929_4902_1_652 B)) (ec73929_4902_1_796 B K)) (ec73929_4902_1_22 (ec73929_4902_1_692 K)) (ec73929_4902_1_796 B K)) (@ec73929_4902_1_309 (ec73929_4902_1_788 B K) (ec73929_4902_1_788 B K) (ec73929_4902_1_748 B K H a) (ec73929_4902_1_1 (ec73929_4902_1_788 B K))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1063 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_4902_1_637 B K) (ec73929_4902_1_871 B K) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_848 B K H a) (ec73929_4902_1_871 B K)) (ec73929_4902_1_855 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_567 B K H a) (ec73929_4902_1_637 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_20 (ec73929_4902_1_567 B K H a) (ec73929_4902_1_848 B K H a) (ec73929_4902_1_637 B K) (ec73929_4902_1_871 B K) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_1054 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1073 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_690 B) (ec73929_4902_1_882 B K H a)) (ec73929_4902_1_903 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_329 B) (ec73929_4902_1_529 B K H a)) (ec73929_4902_1_903 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_749 B (ec73929_4902_1_529 B K H a) (ec73929_4902_1_882 B K H a) (ec73929_4902_1_903 B K H a) (ec73929_4902_1_960 B) (ec73929_4902_1_1048 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1086 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_329 B) (ec73929_4902_1_529 B K H a)) (ec73929_4902_1_903 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1073 B K H a (@ec73929_4902_1_700 B (ec73929_4902_1_847 B K H a) (ec73929_4902_1_881 B K H a) (ec73929_4902_1_572 B) (@ec73929_4902_1_309 (ec73929_4902_1_847 B K H a) (ec73929_4902_1_847 B K H a) (ec73929_4902_1_573 B) (ec73929_4902_1_1 (ec73929_4902_1_847 B K H a))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1089 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_4902_1_210 B K) (ec73929_4902_1_794 B K) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_903 B K H a) (ec73929_4902_1_794 B K)) (ec73929_4902_1_855 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_210 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_20 (ec73929_4902_1_649 B K H a) (ec73929_4902_1_903 B K H a) (ec73929_4902_1_210 B K) (ec73929_4902_1_794 B K) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_1086 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1108 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_903 B K H a) (ec73929_4902_1_794 B K)) (ec73929_4902_1_855 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_210 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1089 B K H a (@ec73929_4902_1_706 K B (ec73929_4902_1_688 B) (ec73929_4902_1_794 B K) (ec73929_4902_1_930 K) (ec73929_4902_1_929 B) (@ec73929_4902_1_705 K (ec73929_4902_1_688 B) (ec73929_4902_1_741 B) (ec73929_4902_1_794 B K) (ec73929_4902_1_947 B) (@ec73929_4902_1_651 K (ec73929_4902_1_741 B) (ec73929_4902_1_794 B K) ec73929_4902_1_243 (ec73929_4902_1_794 B K) (@ec73929_4902_1_609 K (ec73929_4902_1_661 B) ec73929_4902_1_243 (ec73929_4902_1_763 B K) ec73929_4902_1_243 (ec73929_4902_1_794 B K) (@ec73929_4902_1_297 (ec73929_4902_1_661 B) (ec73929_4902_1_661 B) K ec73929_4902_1_247 (ec73929_4902_1_833 B)) (ec73929_4902_1_604 K) (ec73929_4902_1_799 B K)) (ec73929_4902_1_744 B) (ec73929_4902_1_799 B K))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1112 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_210 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1108 B K H a (@ec73929_4902_1_32 (ec73929_4902_1_881 B K H a) (ec73929_4902_1_794 B K) (ec73929_4902_1_825 B K H a) (ec73929_4902_1_572 B) (@ec73929_4902_1_32 (ec73929_4902_1_847 B K H a) (ec73929_4902_1_794 B K) (ec73929_4902_1_784 B K H a) (ec73929_4902_1_573 B) (@ec73929_4902_1_32 (ec73929_4902_1_789 B K) (ec73929_4902_1_794 B K) ec73929_4902_1_243 (ec73929_4902_1_748 B K H a) (@ec73929_4902_1_10 (ec73929_4902_1_758 B K) ec73929_4902_1_243 (ec73929_4902_1_763 B K) ec73929_4902_1_243 ec73929_4902_1_243 (@ec73929_4902_1_42 (ec73929_4902_1_655 B) (ec73929_4902_1_661 B) K ec73929_4902_1_247 (ec73929_4902_1_526 B ec73929_4902_1_247 ec73929_4902_1_809)) ec73929_4902_1_308))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1115 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_4902_1_786 B K H a) (ec73929_4902_1_855 B K H a) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_855 B K H a)) ec73929_4902_1_243 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_243 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_4902_1_16 (ec73929_4902_1_729 B K H a) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_786 B K H a) (ec73929_4902_1_855 B K H a) ec73929_4902_1_243 (ec73929_4902_1_1112 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1122 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_848 B K H a) (ec73929_4902_1_871 B K)) (ec73929_4902_1_855 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_567 B K H a) (ec73929_4902_1_637 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1063 B K H a (ec73929_4902_1_1060 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1126 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_567 B K H a) (ec73929_4902_1_637 B K)) (ec73929_4902_1_855 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1122 B K H a (@ec73929_4902_1_851 B K H a (ec73929_4902_1_831 B K) (ec73929_4902_1_825 B K H a) (ec73929_4902_1_572 B) (@ec73929_4902_1_851 B K H a (ec73929_4902_1_793 B K) (ec73929_4902_1_784 B K H a) (ec73929_4902_1_573 B) (@ec73929_4902_1_32 (ec73929_4902_1_788 B K) (ec73929_4902_1_793 B K) ec73929_4902_1_243 (ec73929_4902_1_748 B K H a) (@ec73929_4902_1_10 (ec73929_4902_1_759 B K) ec73929_4902_1_243 (ec73929_4902_1_764 B K) ec73929_4902_1_243 ec73929_4902_1_243 (@ec73929_4902_1_42 (ec73929_4902_1_652 B) (ec73929_4902_1_660 B) K ec73929_4902_1_247 (ec73929_4902_1_526 B ec73929_4902_1_249 ec73929_4902_1_809)) ec73929_4902_1_308))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1135 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_855 B K H a)) ec73929_4902_1_243 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_243 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1115 B K H a (ec73929_4902_1_1126 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1136 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_243 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1135 B K H a (@ec73929_4902_1_36 (ec73929_4902_1_855 B K H a) (ec73929_4902_1_855 B K H a) (ec73929_4902_1_282 (ec73929_4902_1_562 B) (ec73929_4902_1_822 B K H a)) ec73929_4902_1_243 (@ec73929_4902_1_43 (ec73929_4902_1_572 B) (ec73929_4902_1_825 B K H a) (ec73929_4902_1_562 B) (ec73929_4902_1_822 B K H a) (@ec73929_4902_1_65 B ec73929_4902_1_247 ec73929_4902_1_245 ec73929_4902_1_195 ec73929_4902_1_804) (@ec73929_4902_1_43 (ec73929_4902_1_573 B) (ec73929_4902_1_784 B K H a) (ec73929_4902_1_561 B) (ec73929_4902_1_782 B K H a) (@ec73929_4902_1_65 B ec73929_4902_1_249 ec73929_4902_1_245 ec73929_4902_1_195 ec73929_4902_1_804) (@ec73929_4902_1_43 (ec73929_4902_1_748 B K H a) ec73929_4902_1_243 (ec73929_4902_1_743 B K H a) ec73929_4902_1_243 (@ec73929_4902_1_31 K ec73929_4902_1_247 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_592 B K H a) (@ec73929_4902_1_31 (ec73929_4902_1_103 B K H a) ec73929_4902_1_247 ec73929_4902_1_245 ec73929_4902_1_195 ec73929_4902_1_804)) ec73929_4902_1_38))) (@ec73929_4902_1_10 (ec73929_4902_1_572 B) (ec73929_4902_1_825 B K H a) (ec73929_4902_1_562 B) (ec73929_4902_1_822 B K H a) ec73929_4902_1_243 (ec73929_4902_1_394 B ec73929_4902_1_247 ec73929_4902_1_810) (@ec73929_4902_1_10 (ec73929_4902_1_573 B) (ec73929_4902_1_784 B K H a) (ec73929_4902_1_561 B) (ec73929_4902_1_782 B K H a) ec73929_4902_1_243 (ec73929_4902_1_394 B ec73929_4902_1_249 ec73929_4902_1_810) (@ec73929_4902_1_10 (ec73929_4902_1_748 B K H a) ec73929_4902_1_243 (ec73929_4902_1_743 B K H a) ec73929_4902_1_243 ec73929_4902_1_243 (@ec73929_4902_1_42 (ec73929_4902_1_619 B K H a) (ec73929_4902_1_592 B K H a) K ec73929_4902_1_247 (ec73929_4902_1_382 (ec73929_4902_1_103 B K H a) ec73929_4902_1_247 ec73929_4902_1_810)) ec73929_4902_1_308))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1137 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_4902_1_48) ec73929_4902_1_243 ec73929_4902_1_243 → @Eq.{1} Real ec73929_4902_1_311 ec73929_4902_1_243 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_4902_1_48) (ec73929_4902_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_311 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec73929_4902_1_48) (ec73929_4902_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_243 ec73929_4902_1_243 ec73929_4902_1_311 (ec73929_4902_1_1136 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1138 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_4902_1_311 ec73929_4902_1_243 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_4902_1_48) (ec73929_4902_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_311 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1137 B K H a (@le_refl.{0} Real ec73929_4902_1_48 ec73929_4902_1_243)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1139 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_4902_1_48) (ec73929_4902_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a)) ec73929_4902_1_311 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_4902_1_1138 B K H a (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec73929_4902_1_311 (@ec73929_4902_1_119 ec73929_4902_1_311 (nat_lit 0) (@Nat.cast_zero.{0} Real ec73929_4902_1_85)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1140 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec73929_4902_1_729 B K H a) (ec73929_4902_1_786 B K H a) (ec73929_4902_1_1139 B K H a)

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_183 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_187 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) Prop

omit g [Fact p.Prime] in
theorem ec73929_5836_1_197 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.mono (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_225 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1), (∀ (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Exists.casesOn.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_314 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_312 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_312 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_28 (ec73929_5836_1_312 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_316 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec73929_5836_1_312 B K H a) c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_312 B K H a) b) d :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_34 (ec73929_5836_1_312 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_317 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b b' c : Real}, @Eq.{1} Real (ec73929_5836_1_61 B K H a) (ec73929_5836_1_312 B K H a) → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_312 B K H a) b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_61 B K H a) b) c :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_21 (ec73929_5836_1_61 B K H a) (ec73929_5836_1_312 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_324 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b b' c : Real}, @Eq.{1} Real (ec73929_5836_1_94 B K H a) (ec73929_5836_1_298 B K H a ec73929_5836_1_126) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_298 B K H a ec73929_5836_1_126) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_94 B K H a) b) c :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_94 B K H a) (ec73929_5836_1_298 B K H a ec73929_5836_1_126)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_346 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (ec73929_5836_1_286 B K H a)) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_286 B K H a) b₂)) d :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_264 K (ec73929_5836_1_286 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_348 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_344 B K H a)) (ec73929_5836_1_344 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_1 (ec73929_5836_1_344 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_349 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_344 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_344 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_28 (ec73929_5836_1_344 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_357 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_353 B K H a) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_353 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_31 (ec73929_5836_1_353 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_359 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_353 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_353 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_28 (ec73929_5836_1_353 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_376 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_312 B K H a) ec73929_5836_1_126) (ec73929_5836_1_312 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_312 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ ec73929_5836_1_126)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ (ec73929_5836_1_312 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_31 (ec73929_5836_1_312 B K H a) ec73929_5836_1_126 (ec73929_5836_1_312 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_390 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_388 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_388 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_28 (ec73929_5836_1_388 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_391 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_388 B K H a)) (ec73929_5836_1_388 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_1 (ec73929_5836_1_388 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_392 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_389 B K H a) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_389 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_31 (ec73929_5836_1_389 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_394 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_393 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_393 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_28 (ec73929_5836_1_393 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_395 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_126 (ec73929_5836_1_344 B K H a)) (ec73929_5836_1_344 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73929_5836_1_126) (ec73929_5836_1_344 B K H a)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec73929_5836_1_344 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_136 (ec73929_5836_1_344 B K H a) (ec73929_5836_1_344 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_404 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec73929_5836_1_118) ec73929_5836_1_123) (ec73929_5836_1_286 B K H a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec73929_5836_1_118) (ec73929_5836_1_286 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_140 (ec73929_5836_1_286 B K H a) (ec73929_5836_1_286 B K H a) K ec73929_5836_1_118 (ec73929_5836_1_230 (ec73929_5836_1_149 B K H a) ec73929_5836_1_118 ec73929_5836_1_354)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_418 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_126 (ec73929_5836_1_388 B K H a)) (ec73929_5836_1_388 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73929_5836_1_126) (ec73929_5836_1_388 B K H a)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec73929_5836_1_388 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_136 (ec73929_5836_1_388 B K H a) (ec73929_5836_1_388 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_433 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_329 B K H a) ec73929_5836_1_126) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_329 B K H a) ec73929_5836_1_126)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_330 B K H a) ec73929_5836_1_126) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Mathlib.Tactic.Ring.Common.add_pf_add_overlap.{0} Real Real.instCommSemiring (ec73929_5836_1_329 B K H a) ec73929_5836_1_126 (ec73929_5836_1_329 B K H a) ec73929_5836_1_126 (ec73929_5836_1_330 B K H a) ec73929_5836_1_126 (@ec73929_5836_1_25 (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a) (ec73929_5836_1_271 B K H a) K ec73929_5836_1_118 (@ec73929_5836_1_25 ec73929_5836_1_123 ec73929_5836_1_123 ec73929_5836_1_124 (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73929_5836_1_190 ec73929_5836_1_123) (nat_lit 2) ec73929_5836_1_99 (@Mathlib.Meta.NormNum.isNat_add.{0} Real ec73929_5836_1_99 ec73929_5836_1_132 ec73929_5836_1_123 ec73929_5836_1_123 (nat_lit 1) (nat_lit 1) (nat_lit 2) ec73929_5836_1_155 ec73929_5836_1_120 ec73929_5836_1_120 (@Eq.refl.{1} Nat (nat_lit 2)))))) ec73929_5836_1_138

omit g [Fact p.Prime] in
theorem ec73929_5836_1_436 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_61 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_269 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_44 (ec73929_5836_1_269 B K H a) (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 ec73929_5836_1_134 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a)) (@Eq.{1} Real (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a)) (@Eq.{1} Real (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_269 B K H a) (ec73929_5836_1_245 B K H a _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_269 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_439 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_94 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_275 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_44 (ec73929_5836_1_275 B K H a) (ec73929_5836_1_94 B K H a) ec73929_5836_1_118 ec73929_5836_1_134 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_275 B K H a) (ec73929_5836_1_275 B K H a)) (@Eq.{1} Real (ec73929_5836_1_275 B K H a) (ec73929_5836_1_275 B K H a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_275 B K H a) (ec73929_5836_1_275 B K H a)) (@Eq.{1} Real (ec73929_5836_1_275 B K H a) (ec73929_5836_1_275 B K H a))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_275 B K H a) (ec73929_5836_1_252 B K H a _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_275 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_440 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_269 B K H a) ec73929_5836_1_126)) (ec73929_5836_1_344 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_264 K (ec73929_5836_1_269 B K H a) ec73929_5836_1_126 (ec73929_5836_1_329 B K H a) ec73929_5836_1_126 (ec73929_5836_1_344 B K H a) (@ec73929_5836_1_140 (ec73929_5836_1_269 B K H a) (ec73929_5836_1_269 B K H a) K ec73929_5836_1_118 (ec73929_5836_1_230 (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 ec73929_5836_1_354)) (ec73929_5836_1_268 K) (ec73929_5836_1_349 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_441 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_149 B K H a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_286 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_44 (ec73929_5836_1_286 B K H a) (ec73929_5836_1_149 B K H a) ec73929_5836_1_118 ec73929_5836_1_134 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_286 B K H a) (ec73929_5836_1_286 B K H a)) (@Eq.{1} Real (ec73929_5836_1_286 B K H a) (ec73929_5836_1_286 B K H a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_286 B K H a) (ec73929_5836_1_286 B K H a)) (@Eq.{1} Real (ec73929_5836_1_286 B K H a) (ec73929_5836_1_286 B K H a))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_286 B K H a) (ec73929_5836_1_265 B K H a _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_286 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_452 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_132 (ec73929_5836_1_274 B K H a) (ec73929_5836_1_424 B K H a))) ec73929_5836_1_126 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_432 B K H a)) ec73929_5836_1_126 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_34 (ec73929_5836_1_432 B K H a) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_132 (ec73929_5836_1_274 B K H a) (ec73929_5836_1_424 B K H a)) ec73929_5836_1_126 (@ec73929_5836_1_48 (ec73929_5836_1_275 B K H a) (ec73929_5836_1_425 B K H a) (ec73929_5836_1_274 B K H a) (ec73929_5836_1_424 B K H a) (@ec73929_5836_1_14 (ec73929_5836_1_94 B K H a) ec73929_5836_1_118 ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362) (@ec73929_5836_1_48 (ec73929_5836_1_261 B) (ec73929_5836_1_421 B K H a) (ec73929_5836_1_256 B) (ec73929_5836_1_420 B K H a) (@ec73929_5836_1_56 B ec73929_5836_1_118 ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362) (@ec73929_5836_1_48 (ec73929_5836_1_258 B) (ec73929_5836_1_416 B K H a) (ec73929_5836_1_255 B) (ec73929_5836_1_415 B K H a) (@ec73929_5836_1_56 B ec73929_5836_1_121 ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362) (@ec73929_5836_1_48 (ec73929_5836_1_334 B K H a) (ec73929_5836_1_406 B K H a) (ec73929_5836_1_332 B K H a) (ec73929_5836_1_407 B K H a) (@ec73929_5836_1_146 K (ec73929_5836_1_286 B K H a) (ec73929_5836_1_282 B K H a) (@ec73929_5836_1_14 (ec73929_5836_1_149 B K H a) ec73929_5836_1_118 ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362)) (@ec73929_5836_1_48 (ec73929_5836_1_335 B K) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_336 B K) (ec73929_5836_1_386 B K H a) (@ec73929_5836_1_146 K (ec73929_5836_1_285 B) (ec73929_5836_1_290 B) (@ec73929_5836_1_215 B ec73929_5836_1_107 ec73929_5836_1_109 ec73929_5836_1_368)) (@ec73929_5836_1_48 (ec73929_5836_1_333 B K) (ec73929_5836_1_345 B K H a) (ec73929_5836_1_337 B K) (ec73929_5836_1_340 B K H a) (@ec73929_5836_1_146 K (ec73929_5836_1_288 B) (ec73929_5836_1_291 B) (@ec73929_5836_1_218 B ec73929_5836_1_107 ec73929_5836_1_109 ec73929_5836_1_368)) (@ec73929_5836_1_48 (ec73929_5836_1_330 B K H a) ec73929_5836_1_126 (ec73929_5836_1_325 B K H a) ec73929_5836_1_126 (@ec73929_5836_1_146 K (ec73929_5836_1_271 B K H a) (ec73929_5836_1_263 B K H a) (@ec73929_5836_1_14 (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 ec73929_5836_1_124 ec73929_5836_1_105 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_5836_1_171 ec73929_5836_1_124) (Int.negOfNat (nat_lit 2)) ec73929_5836_1_78 (@ec73929_5836_1_204 ec73929_5836_1_124 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) ec73929_5836_1_181 ec73929_5836_1_217 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 2))))))) ec73929_5836_1_18)))))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_453 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real K (ec73929_5836_1_303 K) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_370 B K H a) (ec73929_5836_1_303 K)) (ec73929_5836_1_389 B K H a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_243 B K H a) K) (ec73929_5836_1_389 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_12 (ec73929_5836_1_243 B K H a) (ec73929_5836_1_370 B K H a) K (ec73929_5836_1_303 K) (ec73929_5836_1_389 B K H a) (@ec73929_5836_1_317 B K H a (ec73929_5836_1_216 B) (ec73929_5836_1_323 B) (ec73929_5836_1_370 B K H a) (ec73929_5836_1_436 B K H a) (@ec73929_5836_1_250 (ec73929_5836_1_163 B) (ec73929_5836_1_305 B) (ec73929_5836_1_323 B) ec73929_5836_1_211 (ec73929_5836_1_450 B) (@ec73929_5836_1_236 (ec73929_5836_1_305 B) (ec73929_5836_1_323 B) (ec73929_5836_1_323 B) (@ec73929_5836_1_76 (ec73929_5836_1_258 B) (ec73929_5836_1_293 B) (@ec73929_5836_1_77 B ec73929_5836_1_121 ec73929_5836_1_123 (ec73929_5836_1_161 B) ec73929_5836_1_116 (ec73929_5836_1_293 B) (ec73929_5836_1_169 B) ec73929_5836_1_360 (@Eq.rec.{0, 1} Real (ec73929_5836_1_293 B) (fun (x : Real) (h : @Eq.{1} Real (ec73929_5836_1_293 B) x) ↦ @Eq.{1} Real (ec73929_5836_1_59 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_116 x) (ec73929_5836_1_293 B)) (ec73929_5836_1_267 B ec73929_5836_1_121 ec73929_5836_1_355) (ec73929_5836_1_293 B) (@Eq.symm.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_293 B) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_293 B)) (@Eq.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_293 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_293 B)) (@Eq.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_293 B))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_293 B) (ec73929_5836_1_272 B _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_293 B))))))) (@ec73929_5836_1_200 (ec73929_5836_1_323 B) (ec73929_5836_1_323 B) ec73929_5836_1_126 (ec73929_5836_1_323 B) (@ec73929_5836_1_139 (ec73929_5836_1_293 B) ec73929_5836_1_126 (ec73929_5836_1_293 B) ec73929_5836_1_126 (ec73929_5836_1_323 B) (ec73929_5836_1_266 B ec73929_5836_1_121 ec73929_5836_1_354) ec73929_5836_1_135 (ec73929_5836_1_327 B)) (ec73929_5836_1_24 (ec73929_5836_1_323 B)) (ec73929_5836_1_327 B)))) (@ec73929_5836_1_316 B K H a (ec73929_5836_1_323 B) (ec73929_5836_1_307 B ec73929_5836_1_126) (ec73929_5836_1_370 B K H a) (@ec73929_5836_1_48 (ec73929_5836_1_293 B) ec73929_5836_1_126 (ec73929_5836_1_288 B) ec73929_5836_1_126 (@ec73929_5836_1_218 B ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362) ec73929_5836_1_18) (ec73929_5836_1_376 B K H a (ec73929_5836_1_288 B) (ec73929_5836_1_314 B K H a))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_454 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_370 B K H a) (ec73929_5836_1_303 K)) (ec73929_5836_1_389 B K H a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_243 B K H a) K) (ec73929_5836_1_389 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_453 B K H a (ec73929_5836_1_435 K)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_455 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) K (ec73929_5836_1_202 B K H a)) (ec73929_5836_1_388 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_311 K (ec73929_5836_1_202 B K H a) (ec73929_5836_1_371 B K H a) (ec73929_5836_1_388 B K H a) (ec73929_5836_1_435 K) (@ec73929_5836_1_317 B K H a (ec73929_5836_1_148 B) (ec73929_5836_1_322 B) (ec73929_5836_1_371 B K H a) (ec73929_5836_1_436 B K H a) (ec73929_5836_1_451 B) (@ec73929_5836_1_316 B K H a (ec73929_5836_1_322 B) (ec73929_5836_1_320 B) (ec73929_5836_1_371 B K H a) (ec73929_5836_1_403 B) (ec73929_5836_1_376 B K H a (ec73929_5836_1_285 B) (ec73929_5836_1_314 B K H a)))) (@ec73929_5836_1_284 K (ec73929_5836_1_371 B K H a) (ec73929_5836_1_388 B K H a) ec73929_5836_1_126 (ec73929_5836_1_388 B K H a) (@ec73929_5836_1_347 B K (ec73929_5836_1_312 B K H a) (ec73929_5836_1_335 B K) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_388 B K H a) (ec73929_5836_1_411 B K) (ec73929_5836_1_440 B K H a) (ec73929_5836_1_395 B K H a (ec73929_5836_1_335 B K) (ec73929_5836_1_348 B K H a))) (ec73929_5836_1_24 (ec73929_5836_1_371 B K H a)) (ec73929_5836_1_390 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_456 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) K (ec73929_5836_1_228 B K H a)) (ec73929_5836_1_393 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_311 K (ec73929_5836_1_228 B K H a) (ec73929_5836_1_372 B K H a) (ec73929_5836_1_393 B K H a) (ec73929_5836_1_435 K) (@ec73929_5836_1_21 (ec73929_5836_1_149 B K H a) (ec73929_5836_1_319 B K H a) (ec73929_5836_1_148 B) (ec73929_5836_1_322 B) (ec73929_5836_1_372 B K H a) (ec73929_5836_1_441 B K H a) (ec73929_5836_1_451 B) (@ec73929_5836_1_34 (ec73929_5836_1_319 B K H a) (ec73929_5836_1_322 B) (ec73929_5836_1_320 B) (ec73929_5836_1_372 B K H a) (ec73929_5836_1_403 B) (@ec73929_5836_1_136 (ec73929_5836_1_320 B) (ec73929_5836_1_320 B) (ec73929_5836_1_286 B K H a) (ec73929_5836_1_1 (ec73929_5836_1_320 B))))) (@ec73929_5836_1_284 K (ec73929_5836_1_372 B K H a) (ec73929_5836_1_393 B K H a) ec73929_5836_1_126 (ec73929_5836_1_393 B K H a) (@ec73929_5836_1_346 B K H a (ec73929_5836_1_320 B) (ec73929_5836_1_334 B K H a) (ec73929_5836_1_351 B K) (ec73929_5836_1_393 B K H a) (ec73929_5836_1_404 B K H a) (@ec73929_5836_1_347 B K ec73929_5836_1_126 (ec73929_5836_1_335 B K) ec73929_5836_1_126 (ec73929_5836_1_351 B K) (ec73929_5836_1_411 B K) (ec73929_5836_1_268 K) (ec73929_5836_1_28 (ec73929_5836_1_351 B K))) (@ec73929_5836_1_136 (ec73929_5836_1_351 B K) (ec73929_5836_1_351 B K) (ec73929_5836_1_334 B K H a) (ec73929_5836_1_1 (ec73929_5836_1_351 B K)))) (ec73929_5836_1_24 (ec73929_5836_1_372 B K H a)) (ec73929_5836_1_394 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_457 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real B (ec73929_5836_1_304 B) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_388 B K H a) (ec73929_5836_1_304 B)) (ec73929_5836_1_399 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_224 B K H a) B) (ec73929_5836_1_399 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_224 B K H a) (ec73929_5836_1_388 B K H a) B (ec73929_5836_1_304 B) (ec73929_5836_1_399 B K H a) (ec73929_5836_1_455 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_458 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real B (ec73929_5836_1_304 B) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_393 B K H a) (ec73929_5836_1_304 B)) (ec73929_5836_1_402 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_248 B K H a) B) (ec73929_5836_1_402 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_248 B K H a) (ec73929_5836_1_393 B K H a) B (ec73929_5836_1_304 B) (ec73929_5836_1_402 B K H a) (ec73929_5836_1_456 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_459 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_388 B K H a) (ec73929_5836_1_304 B)) (ec73929_5836_1_399 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_224 B K H a) B) (ec73929_5836_1_399 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_457 B K H a (ec73929_5836_1_434 B)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_460 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_393 B K H a) (ec73929_5836_1_304 B)) (ec73929_5836_1_402 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_248 B K H a) B) (ec73929_5836_1_402 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_458 B K H a (ec73929_5836_1_434 B)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_461 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_224 B K H a) B) (ec73929_5836_1_399 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_459 B K H a (@ec73929_5836_1_31 (ec73929_5836_1_388 B K H a) ec73929_5836_1_126 (ec73929_5836_1_388 B K H a) (ec73929_5836_1_261 B) (ec73929_5836_1_390 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_462 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_248 B K H a) B) (ec73929_5836_1_402 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_460 B K H a (@ec73929_5836_1_31 (ec73929_5836_1_393 B K H a) ec73929_5836_1_126 (ec73929_5836_1_393 B K H a) (ec73929_5836_1_261 B) (ec73929_5836_1_394 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_463 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_243 B K H a) K) (ec73929_5836_1_389 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_454 B K H a (@ec73929_5836_1_33 (ec73929_5836_1_288 B) (ec73929_5836_1_312 B K H a) (ec73929_5836_1_303 K) (ec73929_5836_1_352 B K) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_389 B K H a) (@ec73929_5836_1_30 (ec73929_5836_1_288 B) (ec73929_5836_1_259 K) ec73929_5836_1_126 (ec73929_5836_1_333 B K) ec73929_5836_1_126 (ec73929_5836_1_352 B K) (@ec73929_5836_1_5 (ec73929_5836_1_288 B) ec73929_5836_1_123 (ec73929_5836_1_288 B) K ec73929_5836_1_118 (@ec73929_5836_1_35 ec73929_5836_1_107 ec73929_5836_1_123 ec73929_5836_1_107 (ec73929_5836_1_161 B) ec73929_5836_1_121 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_5836_1_128 ec73929_5836_1_107 ec73929_5836_1_123) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_78 (@ec73929_5836_1_198 ec73929_5836_1_107 ec73929_5836_1_123 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_179 ec73929_5836_1_106 ec73929_5836_1_214 ec73929_5836_1_57)))) (ec73929_5836_1_11 (ec73929_5836_1_288 B)) (ec73929_5836_1_28 (ec73929_5836_1_352 B K))) (@ec73929_5836_1_33 (ec73929_5836_1_269 B K H a) ec73929_5836_1_126 (ec73929_5836_1_303 K) (ec73929_5836_1_344 B K H a) ec73929_5836_1_126 (ec73929_5836_1_344 B K H a) (@ec73929_5836_1_30 (ec73929_5836_1_269 B K H a) (ec73929_5836_1_259 K) ec73929_5836_1_126 (ec73929_5836_1_329 B K H a) ec73929_5836_1_126 (ec73929_5836_1_344 B K H a) (@ec73929_5836_1_5 (ec73929_5836_1_269 B K H a) ec73929_5836_1_123 (ec73929_5836_1_269 B K H a) K ec73929_5836_1_118 (ec73929_5836_1_232 (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 ec73929_5836_1_354)) (ec73929_5836_1_11 (ec73929_5836_1_269 B K H a)) (ec73929_5836_1_349 B K H a)) (ec73929_5836_1_24 (ec73929_5836_1_303 K)) (ec73929_5836_1_349 B K H a)) (ec73929_5836_1_395 B K H a (ec73929_5836_1_333 B K) (ec73929_5836_1_348 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_464 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_339 B K H a) (ec73929_5836_1_423 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_389 B K H a) (ec73929_5836_1_423 B K H a)) (ec73929_5836_1_432 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_257 B K H a) (ec73929_5836_1_339 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_257 B K H a) (ec73929_5836_1_389 B K H a) (ec73929_5836_1_339 B K H a) (ec73929_5836_1_423 B K H a) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_463 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_465 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_432 B K H a)) ec73929_5836_1_126 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_452 B K H a (@ec73929_5836_1_10 (ec73929_5836_1_275 B K H a) (ec73929_5836_1_425 B K H a) (ec73929_5836_1_274 B K H a) (ec73929_5836_1_424 B K H a) ec73929_5836_1_126 (ec73929_5836_1_191 (ec73929_5836_1_94 B K H a) ec73929_5836_1_118 ec73929_5836_1_367) (@ec73929_5836_1_10 (ec73929_5836_1_261 B) (ec73929_5836_1_421 B K H a) (ec73929_5836_1_256 B) (ec73929_5836_1_420 B K H a) ec73929_5836_1_126 (ec73929_5836_1_196 B ec73929_5836_1_118 ec73929_5836_1_367) (@ec73929_5836_1_10 (ec73929_5836_1_258 B) (ec73929_5836_1_416 B K H a) (ec73929_5836_1_255 B) (ec73929_5836_1_415 B K H a) ec73929_5836_1_126 (ec73929_5836_1_196 B ec73929_5836_1_121 ec73929_5836_1_367) (@ec73929_5836_1_10 (ec73929_5836_1_334 B K H a) (ec73929_5836_1_406 B K H a) (ec73929_5836_1_332 B K H a) (ec73929_5836_1_407 B K H a) ec73929_5836_1_126 (@ec73929_5836_1_40 (ec73929_5836_1_286 B K H a) (ec73929_5836_1_282 B K H a) K ec73929_5836_1_118 (ec73929_5836_1_191 (ec73929_5836_1_149 B K H a) ec73929_5836_1_118 ec73929_5836_1_367)) (@ec73929_5836_1_10 (ec73929_5836_1_335 B K) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_336 B K) (ec73929_5836_1_386 B K H a) ec73929_5836_1_126 (@ec73929_5836_1_40 (ec73929_5836_1_285 B) (ec73929_5836_1_290 B) K ec73929_5836_1_118 (ec73929_5836_1_234 B ec73929_5836_1_118 ec73929_5836_1_365)) (@ec73929_5836_1_10 (ec73929_5836_1_333 B K) (ec73929_5836_1_345 B K H a) (ec73929_5836_1_337 B K) (ec73929_5836_1_340 B K H a) ec73929_5836_1_126 (@ec73929_5836_1_40 (ec73929_5836_1_288 B) (ec73929_5836_1_291 B) K ec73929_5836_1_118 (ec73929_5836_1_234 B ec73929_5836_1_121 ec73929_5836_1_365)) (@ec73929_5836_1_10 (ec73929_5836_1_330 B K H a) ec73929_5836_1_126 (ec73929_5836_1_325 B K H a) ec73929_5836_1_126 ec73929_5836_1_126 (@ec73929_5836_1_40 (ec73929_5836_1_271 B K H a) (ec73929_5836_1_263 B K H a) K ec73929_5836_1_118 (@ec73929_5836_1_40 ec73929_5836_1_124 ec73929_5836_1_105 (ec73929_5836_1_61 B K H a) ec73929_5836_1_118 (@ec73929_5836_1_92 (ec73929_5836_1_132 ec73929_5836_1_124 ec73929_5836_1_105) (nat_lit 0) (@ec73929_5836_1_176 ec73929_5836_1_124 ec73929_5836_1_105 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec73929_5836_1_155 ec73929_5836_1_217 (ec73929_5836_1_91 (Int.negOfNat (nat_lit 2))) ec73929_5836_1_58)))) ec73929_5836_1_138)))))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_466 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_305 B) (ec73929_5836_1_399 B K H a)) (ec73929_5836_1_409 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_163 B) (ec73929_5836_1_242 B K H a)) (ec73929_5836_1_409 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_163 B) (ec73929_5836_1_305 B) (ec73929_5836_1_242 B K H a) (ec73929_5836_1_399 B K H a) (ec73929_5836_1_409 B K H a) (ec73929_5836_1_450 B) (ec73929_5836_1_461 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_467 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_389 B K H a)) (ec73929_5836_1_387 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_129 B K H a) (ec73929_5836_1_257 B K H a)) (ec73929_5836_1_387 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_129 B K H a) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_257 B K H a) (ec73929_5836_1_389 B K H a) (ec73929_5836_1_387 B K H a) (@ec73929_5836_1_311 K (ec73929_5836_1_61 B K H a) (ec73929_5836_1_312 B K H a) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_435 K) (ec73929_5836_1_436 B K H a) (@ec73929_5836_1_284 K (ec73929_5836_1_312 B K H a) (ec73929_5836_1_344 B K H a) ec73929_5836_1_126 (ec73929_5836_1_344 B K H a) (ec73929_5836_1_440 B K H a) (ec73929_5836_1_24 (ec73929_5836_1_312 B K H a)) (ec73929_5836_1_349 B K H a))) (ec73929_5836_1_463 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_468 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_163 B) (ec73929_5836_1_242 B K H a)) (ec73929_5836_1_409 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_466 B K H a (@ec73929_5836_1_306 B (ec73929_5836_1_388 B K H a) (ec73929_5836_1_400 B K H a) (ec73929_5836_1_261 B) (ec73929_5836_1_418 B K H a (ec73929_5836_1_258 B) (ec73929_5836_1_391 B K H a)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_469 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_129 B K H a) (ec73929_5836_1_257 B K H a)) (ec73929_5836_1_387 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_467 B K H a (@ec73929_5836_1_31 (ec73929_5836_1_344 B K H a) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_345 B K H a) (ec73929_5836_1_333 B K) (ec73929_5836_1_433 B K H a))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_470 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_364 B K H a) (ec73929_5836_1_402 B K H a)) (ec73929_5836_1_414 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_219 B K H a) (ec73929_5836_1_262 B K H a)) (ec73929_5836_1_414 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_219 B K H a) (ec73929_5836_1_364 B K H a) (ec73929_5836_1_262 B K H a) (ec73929_5836_1_402 B K H a) (ec73929_5836_1_414 B K H a) (@ec73929_5836_1_324 B K H a (ec73929_5836_1_163 B) (ec73929_5836_1_305 B) (ec73929_5836_1_364 B K H a) (ec73929_5836_1_439 B K H a) (ec73929_5836_1_450 B) (@ec73929_5836_1_136 (ec73929_5836_1_305 B) (ec73929_5836_1_305 B) (ec73929_5836_1_275 B K H a) (ec73929_5836_1_1 (ec73929_5836_1_305 B)))) (ec73929_5836_1_462 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_471 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_219 B K H a) (ec73929_5836_1_262 B K H a)) (ec73929_5836_1_414 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_470 B K H a (@ec73929_5836_1_19 (ec73929_5836_1_305 B) (ec73929_5836_1_402 B K H a) (ec73929_5836_1_410 B K H a) (ec73929_5836_1_275 B K H a) (@ec73929_5836_1_306 B (ec73929_5836_1_393 B K H a) (ec73929_5836_1_401 B K H a) (ec73929_5836_1_261 B) (@ec73929_5836_1_136 (ec73929_5836_1_393 B K H a) (ec73929_5836_1_393 B K H a) (ec73929_5836_1_258 B) (ec73929_5836_1_1 (ec73929_5836_1_393 B K H a)))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_472 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_297 B K H a) (ec73929_5836_1_387 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_414 B K H a) (ec73929_5836_1_387 B K H a)) (ec73929_5836_1_432 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_321 B K H a) (ec73929_5836_1_297 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_321 B K H a) (ec73929_5836_1_414 B K H a) (ec73929_5836_1_297 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_471 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_473 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_381 B K H a) (ec73929_5836_1_409 B K H a)) (ec73929_5836_1_423 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_229 B K H a) (ec73929_5836_1_287 B K H a)) (ec73929_5836_1_423 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_23 (ec73929_5836_1_229 B K H a) (ec73929_5836_1_381 B K H a) (ec73929_5836_1_287 B K H a) (ec73929_5836_1_409 B K H a) (ec73929_5836_1_423 B K H a) (@ec73929_5836_1_324 B K H a (ec73929_5836_1_188 B K H a) (ec73929_5836_1_353 B K H a) (ec73929_5836_1_381 B K H a) (ec73929_5836_1_439 B K H a) (@ec73929_5836_1_311 K (ec73929_5836_1_149 B K H a) (ec73929_5836_1_319 B K H a) (ec73929_5836_1_353 B K H a) (ec73929_5836_1_435 K) (ec73929_5836_1_441 B K H a) (@ec73929_5836_1_284 K (ec73929_5836_1_319 B K H a) (ec73929_5836_1_353 B K H a) ec73929_5836_1_126 (ec73929_5836_1_353 B K H a) (@ec73929_5836_1_346 B K H a ec73929_5836_1_126 (ec73929_5836_1_334 B K H a) ec73929_5836_1_126 (ec73929_5836_1_353 B K H a) (ec73929_5836_1_404 B K H a) (ec73929_5836_1_268 K) (ec73929_5836_1_359 B K H a)) (ec73929_5836_1_24 (ec73929_5836_1_319 B K H a)) (ec73929_5836_1_359 B K H a))) (@ec73929_5836_1_136 (ec73929_5836_1_353 B K H a) (ec73929_5836_1_353 B K H a) (ec73929_5836_1_275 B K H a) (ec73929_5836_1_1 (ec73929_5836_1_353 B K H a)))) (ec73929_5836_1_468 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_474 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_229 B K H a) (ec73929_5836_1_287 B K H a)) (ec73929_5836_1_423 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_473 B K H a (@ec73929_5836_1_19 (ec73929_5836_1_353 B K H a) (ec73929_5836_1_409 B K H a) (ec73929_5836_1_417 B K H a) (ec73929_5836_1_275 B K H a) (@ec73929_5836_1_357 B K H a (ec73929_5836_1_400 B K H a) (ec73929_5836_1_413 B K H a) (ec73929_5836_1_261 B) (@ec73929_5836_1_357 B K H a (ec73929_5836_1_388 B K H a) (ec73929_5836_1_408 B K H a) (ec73929_5836_1_258 B) (ec73929_5836_1_418 B K H a (ec73929_5836_1_334 B K H a) (ec73929_5836_1_391 B K H a)))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_475 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_414 B K H a) (ec73929_5836_1_387 B K H a)) (ec73929_5836_1_432 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_321 B K H a) (ec73929_5836_1_297 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_472 B K H a (ec73929_5836_1_469 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_476 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_389 B K H a) (ec73929_5836_1_423 B K H a)) (ec73929_5836_1_432 B K H a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_257 B K H a) (ec73929_5836_1_339 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_464 B K H a (ec73929_5836_1_474 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_477 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_321 B K H a) (ec73929_5836_1_297 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_475 B K H a (@ec73929_5836_1_19 (ec73929_5836_1_410 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_425 B K H a) (ec73929_5836_1_275 B K H a) (@ec73929_5836_1_19 (ec73929_5836_1_401 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_421 B K H a) (ec73929_5836_1_261 B) (@ec73929_5836_1_19 (ec73929_5836_1_393 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_416 B K H a) (ec73929_5836_1_258 B) (@ec73929_5836_1_19 (ec73929_5836_1_351 B K) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_406 B K H a) (ec73929_5836_1_334 B K H a) (@ec73929_5836_1_136 (ec73929_5836_1_387 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_335 B K) (ec73929_5836_1_1 (ec73929_5836_1_387 B K H a)))))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_478 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec73929_5836_1_375 B K H a) (ec73929_5836_1_432 B K H a) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_432 B K H a)) ec73929_5836_1_126 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_126 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_5836_1_21 (ec73929_5836_1_374 B K H a) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_375 B K H a) (ec73929_5836_1_432 B K H a) ec73929_5836_1_126 (ec73929_5836_1_477 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_479 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_257 B K H a) (ec73929_5836_1_339 B K H a)) (ec73929_5836_1_432 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_476 B K H a (@ec73929_5836_1_392 B K H a (ec73929_5836_1_417 B K H a) (ec73929_5836_1_425 B K H a) (ec73929_5836_1_275 B K H a) (@ec73929_5836_1_392 B K H a (ec73929_5836_1_413 B K H a) (ec73929_5836_1_421 B K H a) (ec73929_5836_1_261 B) (@ec73929_5836_1_392 B K H a (ec73929_5836_1_408 B K H a) (ec73929_5836_1_416 B K H a) (ec73929_5836_1_258 B) (@ec73929_5836_1_392 B K H a (ec73929_5836_1_388 B K H a) (ec73929_5836_1_406 B K H a) (ec73929_5836_1_334 B K H a) (@ec73929_5836_1_392 B K H a (ec73929_5836_1_344 B K H a) (ec73929_5836_1_387 B K H a) (ec73929_5836_1_335 B K) (@ec73929_5836_1_19 (ec73929_5836_1_344 B K H a) (ec73929_5836_1_344 B K H a) (ec73929_5836_1_345 B K H a) (ec73929_5836_1_333 B K) (ec73929_5836_1_433 B K H a)))))))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_480 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_432 B K H a) (ec73929_5836_1_432 B K H a)) ec73929_5836_1_126 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_126 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_478 B K H a (ec73929_5836_1_479 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_481 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_126 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_480 B K H a (ec73929_5836_1_465 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_482 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) ec73929_5836_1_126 ec73929_5836_1_126 → @Eq.{1} Real ec73929_5836_1_150 ec73929_5836_1_126 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) (ec73929_5836_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_150 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) (ec73929_5836_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_126 ec73929_5836_1_126 ec73929_5836_1_150 (ec73929_5836_1_481 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_483 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec73929_5836_1_150 ec73929_5836_1_126 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) (ec73929_5836_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_150 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_482 B K H a (@le_refl.{0} Real ec73929_5836_1_46 ec73929_5836_1_126)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_484 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) (ec73929_5836_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a)) ec73929_5836_1_150 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_483 B K H a (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec73929_5836_1_150 (@ec73929_5836_1_80 ec73929_5836_1_150 (nat_lit 0) (@Nat.cast_zero.{0} Real ec73929_5836_1_70)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_485 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec73929_5836_1_374 B K H a) (ec73929_5836_1_375 B K H a) (ec73929_5836_1_484 B K H a)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_495 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_122 p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_502 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_197 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_5836_1_508 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_183 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_552 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_495 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_615 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_552 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_677 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_615 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_743 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_677 p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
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

@[reducible] noncomputable def ec74239_1547_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec74239_1547_1_21

@[reducible] noncomputable def ec74239_1547_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_2

@[reducible] noncomputable def ec74239_1547_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_45

@[reducible] noncomputable def ec74239_1547_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec74239_1547_1_44

@[reducible] noncomputable def ec74239_1547_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_64

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


