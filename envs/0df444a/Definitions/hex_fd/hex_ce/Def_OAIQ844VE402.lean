-- Prove2me | Definitions.hex_fd.hex_ce.Def_OAIQ844VE402
-- name    : OAIQ844VE402
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:10:30.581562+00:00
-- url     : https://prove2.me/theorems/fdce461c-c075-5c6d-aa1e-14c859274a87
-- title:
--   Definitions bundle OAIQ844VE402 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 567 declarations of OpenAI's Lean: 254 definitions and 313 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_352`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_501`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_234`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_263`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_296`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_341`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_349`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_354`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4902_1_356` and 214 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE393` and `OAIQ844VE395` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE409`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_67.hex_1c.Def_OAIQ844VE393
import Definitions.hex_cf.hex_d2.Def_OAIQ844VE395

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec73929_4268_1_352 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_501 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec73929_4268_1_310 B K

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_118 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_139 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_141 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_17 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_142 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_17 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_169 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_68 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_172 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_68 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_173 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_174 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_175 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_176 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_177 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_178 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add k l) Bool.false :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_179 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4665_1_173 B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add k l) Bool.false :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_180 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4665_1_173 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_184 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)) ec73929_4665_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_68 ec73929_4665_1_60) :=
  fun (B : Real) ↦ ec73929_4665_1_172 B ec73929_4665_1_60 ec73929_4665_1_9 (ec73929_4665_1_164 B) (ec73929_4665_1_183 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_186 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4665_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 (Nat.add ec73929_4665_1_50 ec73929_4665_1_57) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4665_1_92 (nat_lit 0) (ec73929_4665_1_23 ec73929_4665_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73929_4665_1_117) (ec73929_4665_1_118 ec73929_4665_1_0 ec73929_4665_1_92 ec73929_4665_1_46 ec73929_4665_1_116) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4665_1_117 ec73929_4665_1_50 ec73929_4665_1_57 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4665_1_117 ec73929_4665_1_35 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4665_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4665_1_25 (nat_lit 0) ec73929_4665_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73929_4665_1_117) (ec73929_4665_1_115 (nat_lit 1) ec73929_4665_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4665_1_156) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4665_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73929_4665_1_25) ec73929_4665_1_92 ec73929_4665_1_41 ec73929_4665_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4665_1_117 ec73929_4665_1_25 ec73929_4665_1_33 (nat_lit 10000000000) (ec73929_4665_1_118 (nat_lit 1) ec73929_4665_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4665_1_156)) (ec73929_4665_1_115 ec73929_4665_1_0 ec73929_4665_1_92 ec73929_4665_1_46 ec73929_4665_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_4665_1_92 ec73929_4665_1_25 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73929_4665_1_80)))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_187 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4665_1_19) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4665_1_48 B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4665_1_92 B ec73929_4665_1_186 (ec73929_4665_1_20 B K H g))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_192 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)) (ec73929_4665_1_6 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_68 ec73929_4665_1_36) :=
  fun (B : Real) ↦ ec73929_4665_1_172 B ec73929_4665_1_36 (ec73929_4665_1_6 B) (ec73929_4665_1_137 B) (ec73929_4665_1_191 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_196 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4665_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_68 ec73929_4665_1_18) :=
  fun (B : Real) ↦ ec73929_4665_1_169 B ec73929_4665_1_18 ec73929_4665_1_65 ec73929_4665_1_63 (ec73929_4665_1_194 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_198 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4665_1_125) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_177 B ec73929_4665_1_125 Bool.false (nat_lit 127) (ec73929_4665_1_179 B ec73929_4665_1_95 (ec73929_4665_1_6 B) ec73929_4665_1_90 ec73929_4665_1_88 (ec73929_4665_1_169 B ec73929_4665_1_45 ec73929_4665_1_95 (ec73929_4665_1_147 B) (ec73929_4665_1_190 B)) (ec73929_4665_1_192 B) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73929_4665_1_92 B (ec73929_4665_1_20 B K H g) ec73929_4665_1_186))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_199 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) ec73929_4665_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_126 ec73929_4665_1_160) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_126 ec73929_4665_1_160 Bool.false Bool.false (ec73929_4665_1_177 B ec73929_4665_1_123 Bool.false (nat_lit 63) (ec73929_4665_1_178 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_4665_1_6 B)) (ec73929_4665_1_62 B) ec73929_4665_1_91 ec73929_4665_1_82 (ec73929_4665_1_176 B (ec73929_4665_1_6 B) ec73929_4665_1_87 (nat_lit 3) (ec73929_4665_1_169 B ec73929_4665_1_36 (ec73929_4665_1_6 B) (ec73929_4665_1_137 B) (ec73929_4665_1_191 B))) (ec73929_4665_1_172 B ec73929_4665_1_32 (ec73929_4665_1_62 B) ec73929_4665_1_108 (ec73929_4665_1_193 B)) (ec73929_4665_1_48 B).2.1))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_200 :
    ∀ (B : Real), @Eq.{1} Real ec73929_4665_1_65 ec73929_4665_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_76 ec73929_4665_1_81) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_178 B ec73929_4665_1_25 ec73929_4665_1_65 ec73929_4665_1_76 ec73929_4665_1_81 (ec73929_4665_1_169 B ec73929_4665_1_4 ec73929_4665_1_25 ec73929_4665_1_34 (ec73929_4665_1_195 B)) (ec73929_4665_1_172 B ec73929_4665_1_18 ec73929_4665_1_65 ec73929_4665_1_63 (ec73929_4665_1_194 B))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_201 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_76 ec73929_4665_1_81) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_200 B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_4665_1_65 ec73929_4665_1_25 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_202 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) ec73929_4665_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_128 ec73929_4665_1_150) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_180 B ec73929_4665_1_128 ec73929_4665_1_150 Bool.false Bool.false (ec73929_4665_1_198 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_203 :
    ∀ (B : Real), @Eq.{1} Real (ec73929_4665_1_109 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4665_1_62 B) ec73929_4665_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_131 ec73929_4665_1_94) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_178 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4665_1_62 B) ec73929_4665_1_13) (ec73929_4665_1_109 B) ec73929_4665_1_131 ec73929_4665_1_94 (ec73929_4665_1_174 B (ec73929_4665_1_62 B) ec73929_4665_1_13 ec73929_4665_1_84 ec73929_4665_1_98 (ec73929_4665_1_169 B ec73929_4665_1_32 (ec73929_4665_1_62 B) ec73929_4665_1_108 (ec73929_4665_1_193 B)) (ec73929_4665_1_169 B ec73929_4665_1_54 ec73929_4665_1_13 (ec73929_4665_1_161 B) (ec73929_4665_1_185 B))) (ec73929_4665_1_172 B ec73929_4665_1_52 (ec73929_4665_1_109 B) (ec73929_4665_1_154 B) (ec73929_4665_1_189 B))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_204 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.mul (Nat.succ (nat_lit 4185)) ec73929_4665_1_113) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_177 B ec73929_4665_1_113 Bool.false (nat_lit 4185) (ec73929_4665_1_201 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_205 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_4665_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4665_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_83 ec73929_4665_1_74) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_179 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_4665_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4665_1_10) ec73929_4665_1_83 ec73929_4665_1_74 (ec73929_4665_1_176 B ec73929_4665_1_65 ec73929_4665_1_78 (nat_lit 594) (ec73929_4665_1_196 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4665_1_173 B) ec73929_4665_1_10 ec73929_4665_1_73 (nat_lit 256) (ec73929_4665_1_172 B (nat_lit 1) ec73929_4665_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46800)) (ec73929_4665_1_197 B)))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_206 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_83 ec73929_4665_1_74) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_205 B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_207 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.mul (Nat.succ (nat_lit 4)) ec73929_4665_1_114) Bool.false :=
  fun (B : Real) ↦ ec73929_4665_1_177 B ec73929_4665_1_114 Bool.false (nat_lit 4) (ec73929_4665_1_206 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_208 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) ec73929_4665_1_158 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_121 ec73929_4665_1_158) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_121 ec73929_4665_1_158 Bool.false Bool.false (ec73929_4665_1_207 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_209 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_131 ec73929_4665_1_94) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_203 B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec73929_4665_1_107 B) (ec73929_4665_1_55 B) Bool.false (nat_lit 1) (nat_lit 2) (ec73929_4665_1_124 B) (@Eq.refl.{1} Bool Bool.true)).1 (ec73929_4665_1_187 B K H g))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_210 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.mul (Nat.succ (nat_lit 63)) ec73929_4665_1_149) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_177 B ec73929_4665_1_149 Bool.false (nat_lit 63) (ec73929_4665_1_209 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_211 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_138 ec73929_4665_1_152) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_138 ec73929_4665_1_152 Bool.false Bool.false (ec73929_4665_1_177 B ec73929_4665_1_134 Bool.false (nat_lit 127) (ec73929_4665_1_178 B ec73929_4665_1_12 ec73929_4665_1_95 ec73929_4665_1_96 ec73929_4665_1_89 (ec73929_4665_1_169 B ec73929_4665_1_53 ec73929_4665_1_12 (ec73929_4665_1_159 B) (ec73929_4665_1_188 B)) (ec73929_4665_1_172 B ec73929_4665_1_45 ec73929_4665_1_95 (ec73929_4665_1_147 B) (ec73929_4665_1_190 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec73929_4665_1_92 Bool.false (nat_lit 10000000000) (nat_lit 1) ec73929_4665_1_80))) (ec73929_4665_1_177 B ec73929_4665_1_151 Bool.false (nat_lit 127) (ec73929_4665_1_178 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_4665_1_26 ec73929_4665_1_11) ec73929_4665_1_12 ec73929_4665_1_146 ec73929_4665_1_97 (ec73929_4665_1_174 B ec73929_4665_1_26 ec73929_4665_1_11 ec73929_4665_1_105 ec73929_4665_1_104 (ec73929_4665_1_176 B ec73929_4665_1_9 ec73929_4665_1_101 (nat_lit 10) (ec73929_4665_1_169 B ec73929_4665_1_60 ec73929_4665_1_9 (ec73929_4665_1_164 B) (ec73929_4665_1_183 B))) (ec73929_4665_1_169 B ec73929_4665_1_64 ec73929_4665_1_11 (ec73929_4665_1_166 B) (ec73929_4665_1_171 B))) (ec73929_4665_1_172 B ec73929_4665_1_53 ec73929_4665_1_12 (ec73929_4665_1_159 B) (ec73929_4665_1_188 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_212 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_136 ec73929_4665_1_135) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_136 ec73929_4665_1_135 Bool.false Bool.false (ec73929_4665_1_177 B ec73929_4665_1_130 Bool.false (nat_lit 1215) (ec73929_4665_1_178 B ec73929_4665_1_65 ec73929_4665_1_9 ec73929_4665_1_78 ec73929_4665_1_102 (ec73929_4665_1_196 B) (ec73929_4665_1_184 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec73929_4665_1_177 B ec73929_4665_1_129 Bool.false (nat_lit 127) (ec73929_4665_1_178 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4665_1_10) ec73929_4665_1_11 ec73929_4665_1_75 ec73929_4665_1_103 (ec73929_4665_1_176 B ec73929_4665_1_10 ec73929_4665_1_72 (nat_lit 10) (ec73929_4665_1_169 B (nat_lit 1) ec73929_4665_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46800)) (ec73929_4665_1_197 B))) (ec73929_4665_1_172 B ec73929_4665_1_64 ec73929_4665_1_11 (ec73929_4665_1_166 B) (ec73929_4665_1_171 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_213 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_86 ec73929_4665_1_119) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_86 ec73929_4665_1_119 Bool.true Bool.false (ec73929_4665_1_177 B ec73929_4665_1_79 Bool.true (nat_lit 4185) (ec73929_4665_1_175 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4665_1_25 (nat_lit 0) ec73929_4665_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4665_1_173 B)) (ec73929_4665_1_172 B ec73929_4665_1_4 ec73929_4665_1_25 ec73929_4665_1_34 (ec73929_4665_1_195 B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec73929_4665_1_204 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_214 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_144 ec73929_4665_1_155) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_144 ec73929_4665_1_155 Bool.false Bool.false (ec73929_4665_1_177 B ec73929_4665_1_143 Bool.false (nat_lit 63) (ec73929_4665_1_178 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4665_1_9) ec73929_4665_1_13 ec73929_4665_1_102 ec73929_4665_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_4665_1_173 B) ec73929_4665_1_9 ec73929_4665_1_102 (ec73929_4665_1_184 B)) (ec73929_4665_1_172 B ec73929_4665_1_54 ec73929_4665_1_13 (ec73929_4665_1_161 B) (ec73929_4665_1_185 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)))) (ec73929_4665_1_212 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_215 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) ec73929_4665_1_165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_163 ec73929_4665_1_165) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_180 B ec73929_4665_1_163 ec73929_4665_1_165 Bool.false Bool.false (ec73929_4665_1_214 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_216 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_128 ec73929_4665_1_150) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_202 B K H g (ec73929_4665_1_210 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_217 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_126 ec73929_4665_1_160) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ ec73929_4665_1_199 B (ec73929_4665_1_211 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_218 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_121 ec73929_4665_1_158) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_208 B (ec73929_4665_1_216 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_219 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4665_1_173 B) (Nat.add ec73929_4665_1_163 ec73929_4665_1_165) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_215 B (ec73929_4665_1_218 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_220 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) B (ec73929_4665_1_106 B)) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) B (ec73929_4665_1_106 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) (Nat.add ec73929_4665_1_181 ec73929_4665_1_182) (ec73929_4665_1_180 B ec73929_4665_1_181 ec73929_4665_1_182 Bool.true Bool.false (ec73929_4665_1_180 B ec73929_4665_1_157 ec73929_4665_1_167 Bool.true Bool.false (ec73929_4665_1_180 B ec73929_4665_1_132 ec73929_4665_1_148 Bool.true Bool.true (ec73929_4665_1_177 B ec73929_4665_1_127 Bool.true (nat_lit 63) (ec73929_4665_1_175 B (ec73929_4665_1_109 B) (ec73929_4665_1_6 B) ec73929_4665_1_93 ec73929_4665_1_88 (ec73929_4665_1_169 B ec73929_4665_1_52 (ec73929_4665_1_109 B) (ec73929_4665_1_154 B) (ec73929_4665_1_189 B)) (ec73929_4665_1_192 B) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec73929_4665_1_107 B) B (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe B (ec73929_4665_1_106 B) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) (Nat.add ec73929_4665_1_47 ec73929_4665_1_58) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_4665_1_107 B) (nat_lit 0) (ec73929_4665_1_22 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73929_4665_1_139 B)) (ec73929_4665_1_142 B (nat_lit 1) (ec73929_4665_1_107 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_4665_1_162 B)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4665_1_139 B) ec73929_4665_1_47 ec73929_4665_1_58 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4665_1_139 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_4665_1_55 B) (nat_lit 0) ec73929_4665_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4665_1_139 B)) (ec73929_4665_1_141 B ec73929_4665_1_2 (ec73929_4665_1_55 B) (ec73929_4665_1_111 B) (ec73929_4665_1_140 B)) (ec73929_4665_1_187 B K H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4665_1_139 B) (ec73929_4665_1_55 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73929_4665_1_107 B)) ec73929_4665_1_37 ec73929_4665_1_38 (ec73929_4665_1_142 B ec73929_4665_1_2 (ec73929_4665_1_55 B) (ec73929_4665_1_111 B) (ec73929_4665_1_140 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4665_1_139 B) (ec73929_4665_1_107 B) ec73929_4665_1_30 (nat_lit 2) (ec73929_4665_1_141 B (nat_lit 1) (ec73929_4665_1_107 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73929_4665_1_162 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73929_4665_1_107 B) (ec73929_4665_1_55 B) Bool.false (nat_lit 1) (nat_lit 1) (ec73929_4665_1_124 B)))))))) (ec73929_4665_1_213 B)) (ec73929_4665_1_217 B)) (ec73929_4665_1_219 B K H g)) (@Eq.refl.{1} Bool Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_221 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) B (ec73929_4665_1_106 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) B (ec73929_4665_1_106 B)) (ec73929_4665_1_220 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_222 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec73929_4665_1_44 B K H a p) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (ec73929_4665_1_44 B K H a p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_4665_1_106 B) (ec73929_4665_1_44 B K H a p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @mul_le_mul_of_nonneg_right.{0} Real Real.instMul (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) Real.instPreorder (ec73929_4665_1_44 B K H a p) B (ec73929_4665_1_106 B) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec73929_4665_1_221 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_223 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (ec73929_4665_1_44 B K H a p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_4665_1_106 B) (ec73929_4665_1_44 B K H a p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4665_1_222 B K H a p g (@Nat.cast_nonneg.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (ec73929_4665_1_28 B K H a p))

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_224 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (ec73929_4665_1_42 p ec_h0) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_4665_1_16 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_4665_1_122 B K H a p) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ @OAI.NumberTheory.ABC.Witt.Deg.mono.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (ec73929_4665_1_42 p ec_h0) (ec73929_4665_1_27 B (ec73929_4665_1_44 B K H a p)) (ec73929_4665_1_122 B K H a p) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_4665_1_16 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) f hf (ec73929_4665_1_223 B K H a p g)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_229 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.ABC.Witt.WDeg.{0, 0} p (ec73929_4665_1_16 B K H a) (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun
    (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (ZMod.commRing p) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_4665_1_16 B K H a) (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) p (ec73929_4665_1_56 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (fun (x : @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) ↦ OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_228 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_228 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.expandW.{0, 0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.input B K H a p ec_h0 i))) → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))
    (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_4665_1_16 B K H a) (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) p (ec73929_4665_1_56 B K H a)) (ec73929_4665_1_122 B K H a p) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4665_1_16 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p)
    (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))
    (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))
    (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (ec73929_4665_1_42 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4665_1_16 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4665_1_16 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) ↦ @MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4665_1_16 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun
    (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))
    (@Algebra.id.{0} (ZMod p) (ec73929_4665_1_42 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid)))) (@OAI.NumberTheory.ABC.Witt.waeval.{0, 0, 0} p (ec73929_4665_1_16 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (@MvPolynomial.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod.commRing p) (@AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0}
    (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ZMod.commRing p) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (ec73929_4665_1_42 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun
    (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) Nat Nat.instAddCommMonoid))) fun (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0))
    (fun (x : @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) ↦ OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_228 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_228 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.expandW.{0, 0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.input B K H a p ec_h0 i)) f) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ @OAI.NumberTheory.ABC.Witt.Deg.waeval_wt.{0, 0, 0, 0} p (ec73929_4665_1_16 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_4665_1_16 B K H a))) (ZMod p) (ZMod p) (ZMod.commRing p) (ZMod.commRing p) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_4665_1_16 B K H a) (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) p (ec73929_4665_1_56 B K H a)) (ec73929_4665_1_122 B K H a p) (@Algebra.id.{0} (ZMod p) (ec73929_4665_1_42 p ec_h0)) f (fun (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (fun (x : @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) ↦ OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_228 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_228 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (ZMod p)) (ec73929_4665_1_66 B K H a p ec_h0)) (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4665_1_225 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (ec73929_4665_1_226 B K H a p ec_h0) (ec73929_4665_1_227 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.expandW.{0, 0} p (ec73929_4665_1_225 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.input B K H a p ec_h0 i)) (ec73929_4665_1_224 B K H a p ec_h0 g f hf)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma cost_away : Deg (scaledWt p away) (B ^ 3 / 2 * Q) (a.pull f) := by
  exact (by rename_i ec_h0; exact (ec73929_4665_1_229 B K H a p ec_h0 g f hf fun (i : Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.ABC.Witt.Deg.expandW_scaled p (ec73929_4665_1_230 B K H a) ec_h0 (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ZMod p) (ZMod.commRing p) (ec73929_4665_1_231 B K H a) ec73929_4665_1_25 (@DFunLike.coe (@RingHom (@MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (OAI.NumberTheory.ABC.Witt.W p (ec73929_4665_1_230 B K H a) (ZMod p)) (ec73929_4665_1_236 B K H a p ec_h0)) (ec73929_4665_1_232 B K H a) (ec73929_4665_1_234 B K H a p ec_h0)) (@MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (fun (x : @MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) ↦ @MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (OAI.NumberTheory.ABC.Witt.W p (ec73929_4665_1_230 B K H a) (ZMod p)) (ec73929_4665_1_236 B K H a p ec_h0)) (@RingHom.instFunLike (@MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@MvPolynomial (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (OAI.NumberTheory.ABC.Witt.W p (ec73929_4665_1_230 B K H a) (ZMod p)) (ec73929_4665_1_236 B K H a p ec_h0)) (ec73929_4665_1_232 B K H a) (ec73929_4665_1_234 B K H a p ec_h0)) (@MvPolynomial.map Int (OAI.NumberTheory.ABC.Witt.W p (ec73929_4665_1_230 B K H a) (ZMod p)) (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int.instCommSemiring (ec73929_4665_1_236 B K H a p ec_h0) (ec73929_4665_1_235 B K H a p ec_h0)) (ec73929_4665_1_233 B K H a i)) (@OAI.NumberTheory.ABC.Witt.Deg.map (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int (OAI.NumberTheory.ABC.Witt.W p (ec73929_4665_1_230 B K H a) (ZMod p)) Int.instCommSemiring (ec73929_4665_1_236 B K H a p ec_h0) ec73929_4665_1_25 (ec73929_4665_1_231 B K H a) (ec73929_4665_1_233 B K H a i) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.away_code B K H a i) (ec73929_4665_1_235 B K H a p ec_h0))))

end

omit g [Fact p.Prime] in
theorem ec73929_4902_1_183 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec73929_4902_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
theorem ec73929_4902_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
theorem ec73929_4902_1_192 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16383000021299100))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_169

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2122836))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_165

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1379640))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_177

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74476))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_215

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_220

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_206

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_263

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_276

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_271

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_293

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_305

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_296

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_336 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_27) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_27 (ec73929_4902_1_9 B) ec73929_4902_1_202

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_323

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_325

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_324

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_342 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_25) :=
  fun (B : Real) ↦ ec73929_4902_1_81 (ec73929_4902_1_9 B) ec73929_4902_1_233

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_343 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) ec73929_4902_1_35) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) ec73929_4902_1_35 (ec73929_4902_1_9 B) ec73929_4902_1_221

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec73929_4902_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec73929_4902_1_40 ec73929_4902_1_61 ec73929_4902_1_223

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec73929_4902_1_18 ec73929_4902_1_63 ec73929_4902_1_208

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_340

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_338

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_341

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_354

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_356

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) ec73929_4902_1_29 ec73929_4902_1_140 ec73929_4902_1_216

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_368

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_371

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_393 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_387

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_395 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_399 :
    Nat :=
  ec73929_4902_1_393 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_383

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_408 :
    Nat :=
  ec73929_4902_1_395 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_420 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_6

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_403

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_426 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_6

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_427 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_423

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_431 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_423

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_432 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_84) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec73929_4902_1_84 ec73929_4902_1_58 ec73929_4902_1_349

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_434 :
    Nat :=
  ec73929_4902_1_427 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_435 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec73929_4902_1_420

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_438 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_95

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec73929_4902_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec73929_4902_1_87 ec73929_4902_1_72 ec73929_4902_1_346

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_441 :
    Nat :=
  ec73929_4902_1_431 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_442 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec73929_4902_1_426

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_444 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_95

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_446 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4902_1_420

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_449 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_51

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_450 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_133

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_452 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4902_1_434

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_455 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73929_4902_1_438

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_459 :
    Nat :=
  Nat.mul (nat_lit 69) ec73929_4902_1_441

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_460 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_133

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_461 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_51

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_465 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9670963835059264360022015)) ec73929_4902_1_446

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_466 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) (nat_lit 1)) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) (nat_lit 1) (ec73929_4902_1_424 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38683855340237057487273808))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_467 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_177

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_468 :
    Nat :=
  Nat.mul (nat_lit 4) ec73929_4902_1_450

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_469 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_83

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_470 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4902_1_461

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_471 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_461

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_472 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_4902_1_449

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_473 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_177

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_476 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_83

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_480 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 142208)) ec73929_4902_1_452

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec73929_4902_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec73929_4902_1_50 ec73929_4902_1_352 ec73929_4902_1_227

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec73929_4902_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec73929_4902_1_41 ec73929_4902_1_352 ec73929_4902_1_234

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_51 ec73929_4902_1_352 ec73929_4902_1_211

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec73929_4902_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec73929_4902_1_28 ec73929_4902_1_352 ec73929_4902_1_222

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_488 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_121

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_489 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_220

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_490 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_121

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_491 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_220

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_494 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_271

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_495 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_165

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_497 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_165

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_501 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_271

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439

omit g [Fact p.Prime] in
theorem ec73929_4902_1_504 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439

omit g [Fact p.Prime] in
theorem ec73929_4902_1_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 ec73929_4902_1_135 ec73929_4902_1_439 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439

omit g [Fact p.Prime] in
theorem ec73929_4902_1_507 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439

omit g [Fact p.Prime] in
theorem ec73929_4902_1_508 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_509 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_215

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_510 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_305

omit g [Fact p.Prime] in
theorem ec73929_4902_1_511 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_502 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_502

omit g [Fact p.Prime] in
theorem ec73929_4902_1_512 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_502

omit g [Fact p.Prime] in
theorem ec73929_4902_1_514 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_502 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_502 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_502

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_515 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_305

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_517 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_215

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_522 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_263

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_523 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_324

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_524 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_324

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_525 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_4902_1_517

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_527 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_263

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec73929_4902_1_126 ec73929_4902_1_61 ec73929_4902_1_432

omit g [Fact p.Prime] in
theorem ec73929_4902_1_530 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 ec73929_4902_1_80 ec73929_4902_1_483 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483

omit g [Fact p.Prime] in
theorem ec73929_4902_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483

omit g [Fact p.Prime] in
theorem ec73929_4902_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_535 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73929_4902_1_523

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_536 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_6) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_6 ec73929_4902_1_107 (ec73929_4902_1_466 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_537 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_293

omit g [Fact p.Prime] in
theorem ec73929_4902_1_538 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_531

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_539 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_293

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_540 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_341

omit g [Fact p.Prime] in
theorem ec73929_4902_1_542 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_531 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_531

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_543 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_341

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_544 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) ec73929_4902_1_100) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) ec73929_4902_1_100 (ec73929_4902_1_345 B) (ec73929_4902_1_343 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_546 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_323

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_547 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_323

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_548 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_356

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_549 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_74) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_74 ec73929_4902_1_352 (ec73929_4902_1_336 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_550 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_356

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec73929_4902_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec73929_4902_1_86 ec73929_4902_1_72 ec73929_4902_1_484

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec73929_4902_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec73929_4902_1_88 ec73929_4902_1_58 ec73929_4902_1_486

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_554 :
    Nat :=
  ec73929_4902_1_395 ec73929_4902_1_371

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_555 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_338

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_556 :
    Nat :=
  ec73929_4902_1_393 ec73929_4902_1_371

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_558 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_338

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_559 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_354

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_560 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_354

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) ec73929_4902_1_75 ec73929_4902_1_352 ec73929_4902_1_373

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4902_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec73929_4902_1_5 ec73929_4902_1_478 ec73929_4902_1_204

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_566 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_368

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_569 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_368

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_25) :=
  ec73929_4902_1_81 ec73929_4902_1_493 ec73929_4902_1_233

omit g [Fact p.Prime] in
theorem ec73929_4902_1_575 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) ec73929_4902_1_123 (ec73929_4902_1_544 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_576 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_383

omit g [Fact p.Prime] in
theorem ec73929_4902_1_577 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_123 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 ec73929_4902_1_179 ec73929_4902_1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_580 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_383

omit g [Fact p.Prime] in
theorem ec73929_4902_1_581 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_123 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_582 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4902_1_569

omit g [Fact p.Prime] in
theorem ec73929_4902_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528

omit g [Fact p.Prime] in
theorem ec73929_4902_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_585 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_95) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_95 (ec73929_4902_1_9 B) (ec73929_4902_1_536 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_588 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_589 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528

omit g [Fact p.Prime] in
theorem ec73929_4902_1_591 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_579

omit g [Fact p.Prime] in
theorem ec73929_4902_1_593 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_589 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_594 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_589 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_589 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_589 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_595 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_579

omit g [Fact p.Prime] in
theorem ec73929_4902_1_597 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_579

omit g [Fact p.Prime] in
theorem ec73929_4902_1_598 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_589 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_589 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_589 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_599 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_579

omit g [Fact p.Prime] in
theorem ec73929_4902_1_600 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_579

omit g [Fact p.Prime] in
theorem ec73929_4902_1_601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553

omit g [Fact p.Prime] in
theorem ec73929_4902_1_602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552

omit g [Fact p.Prime] in
theorem ec73929_4902_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_606 :
    Nat :=
  ec73929_4902_1_427 ec73929_4902_1_403

omit g [Fact p.Prime] in
theorem ec73929_4902_1_607 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552

omit g [Fact p.Prime] in
theorem ec73929_4902_1_608 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553

omit g [Fact p.Prime] in
theorem ec73929_4902_1_610 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 ec73929_4902_1_129 ec73929_4902_1_553 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_613 :
    Nat :=
  ec73929_4902_1_431 ec73929_4902_1_403

omit g [Fact p.Prime] in
theorem ec73929_4902_1_615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 ec73929_4902_1_127 ec73929_4902_1_552 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552

omit g [Fact p.Prime] in
theorem ec73929_4902_1_617 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552

omit g [Fact p.Prime] in
theorem ec73929_4902_1_620 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_611

omit g [Fact p.Prime] in
theorem ec73929_4902_1_621 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_605 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_605

omit g [Fact p.Prime] in
theorem ec73929_4902_1_623 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_605 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_605 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_605

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_624 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_83) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_83 (ec73929_4902_1_290 B K) ec73929_4902_1_485

omit g [Fact p.Prime] in
theorem ec73929_4902_1_625 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_605

omit g [Fact p.Prime] in
theorem ec73929_4902_1_626 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_611 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_611

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_630 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4902_1_613

omit g [Fact p.Prime] in
theorem ec73929_4902_1_631 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564

omit g [Fact p.Prime] in
theorem ec73929_4902_1_632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_633 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_606

omit g [Fact p.Prime] in
theorem ec73929_4902_1_634 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 ec73929_4902_1_97 ec73929_4902_1_564 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_639 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_91) :=
  fun (B : Real) ↦ ec73929_4902_1_137 ec73929_4902_1_493 (ec73929_4902_1_342 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_91) :=
  ec73929_4902_1_137 ec73929_4902_1_63 ec73929_4902_1_574

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_642 :
    Nat :=
  Nat.add ec73929_4902_1_442 ec73929_4902_1_460

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_646 :
    Nat :=
  Nat.add ec73929_4902_1_467 ec73929_4902_1_435

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 524263)) ec73929_4902_1_642

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_650 :
    Nat :=
  Nat.add ec73929_4902_1_460 ec73929_4902_1_467

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_653 :
    Nat :=
  Nat.add ec73929_4902_1_489 ec73929_4902_1_435

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_654 :
    Nat :=
  Nat.add ec73929_4902_1_459 ec73929_4902_1_471

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_656 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_121) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_121 (ec73929_4902_1_47 K) (ec73929_4902_1_624 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_663 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2060)) ec73929_4902_1_654

omit g [Fact p.Prime] in
theorem ec73929_4902_1_664 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4902_1_107) ec73929_4902_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73929_4902_1_107)) (Nat.mul n ec73929_4902_1_207) :=
  ec73929_4902_1_597 ec73929_4902_1_107 ec73929_4902_1_207

omit g [Fact p.Prime] in
theorem ec73929_4902_1_665 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_130 d) :=
  fun (B : Real) ↦ ec73929_4902_1_192 (ec73929_4902_1_639 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_666 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) ec73929_4902_1_130 (ec73929_4902_1_639 B) :=
  fun (B : Real) ↦ ec73929_4902_1_174 (ec73929_4902_1_639 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_667 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec73929_4902_1_184 (ec73929_4902_1_639 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_668 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_130 d) :=
  fun (B : Real) ↦ ec73929_4902_1_186 (ec73929_4902_1_639 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_669 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) d t :=
  fun (B : Real) ↦ ec73929_4902_1_167 (ec73929_4902_1_639 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_670 :
    Nat :=
  Nat.add ec73929_4902_1_468 ec73929_4902_1_489

omit g [Fact p.Prime] in
theorem ec73929_4902_1_671 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_667 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_667 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_667 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 d t :=
  ec73929_4902_1_167 ec73929_4902_1_641

omit g [Fact p.Prime] in
theorem ec73929_4902_1_673 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_130 d) :=
  ec73929_4902_1_192 ec73929_4902_1_641

omit g [Fact p.Prime] in
theorem ec73929_4902_1_674 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_667 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_667 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_667 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 ec73929_4902_1_130 ec73929_4902_1_641 :=
  ec73929_4902_1_174 ec73929_4902_1_641

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec73929_4902_1_184 ec73929_4902_1_641

omit g [Fact p.Prime] in
theorem ec73929_4902_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_130 d) :=
  ec73929_4902_1_186 ec73929_4902_1_641

omit g [Fact p.Prime] in
theorem ec73929_4902_1_678 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_676 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_676 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_676

omit g [Fact p.Prime] in
theorem ec73929_4902_1_679 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_676 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_4902_1_676 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73929_4902_1_676

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_682 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196600)) ec73929_4902_1_670

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_683 :
    Nat :=
  Nat.add ec73929_4902_1_554 ec73929_4902_1_408

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_684 :
    Nat :=
  Nat.add ec73929_4902_1_473 ec73929_4902_1_515

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_685 :
    Nat :=
  Nat.add ec73929_4902_1_488 ec73929_4902_1_497

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_686 :
    Nat :=
  Nat.add ec73929_4902_1_491 ec73929_4902_1_501

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_689 :
    Nat :=
  Nat.add ec73929_4902_1_522 ec73929_4902_1_470

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_691 :
    Nat :=
  Nat.add ec73929_4902_1_444 ec73929_4902_1_548

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_693 :
    Nat :=
  ec73929_4902_1_54 ec73929_4902_1_684

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_694 :
    Nat :=
  ec73929_4902_1_21 ec73929_4902_1_686

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_695 :
    Nat :=
  Nat.add ec73929_4902_1_509 ec73929_4902_1_495

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_697 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_125) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) ec73929_4902_1_125 (ec73929_4902_1_345 B) ec73929_4902_1_563

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_699 :
    Nat :=
  ec73929_4902_1_54 ec73929_4902_1_691

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_701 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_133) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_133 (ec73929_4902_1_329 B) (ec73929_4902_1_585 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_702 :
    Nat :=
  Nat.add ec73929_4902_1_490 ec73929_4902_1_539

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_704 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_695

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_709 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_165) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_165 (ec73929_4902_1_115 B) (ec73929_4902_1_656 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_710 :
    Nat :=
  Nat.add ec73929_4902_1_510 ec73929_4902_1_540

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_711 :
    Nat :=
  Nat.add ec73929_4902_1_449 ec73929_4902_1_566

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_714 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec73929_4902_1_711

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_715 :
    Nat :=
  ec73929_4902_1_54 ec73929_4902_1_710

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_716 :
    Nat :=
  Nat.add ec73929_4902_1_525 ec73929_4902_1_546

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_717 :
    Nat :=
  Nat.add ec73929_4902_1_558 ec73929_4902_1_509

omit g [Fact p.Prime] in
theorem ec73929_4902_1_719 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) ec73929_4902_1_182 (ec73929_4902_1_697 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_720 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_182 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_721 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_182 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_722 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_723 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_132) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_132 ec73929_4902_1_478 (ec73929_4902_1_549 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_724 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1379640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1379640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_725 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_722 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_726 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_722 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_727 :
    Nat :=
  Nat.add ec73929_4902_1_537 ec73929_4902_1_547

omit g [Fact p.Prime] in
theorem ec73929_4902_1_728 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_722 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_730 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_722 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_722 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_731 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_722 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_732 :
    Nat :=
  Nat.add ec73929_4902_1_543 ec73929_4902_1_550

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_733 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_177) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_177 B (ec73929_4902_1_701 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_734 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_716

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_737 :
    Nat :=
  ec73929_4902_1_53 ec73929_4902_1_717

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_738 :
    Nat :=
  Nat.add ec73929_4902_1_472 ec73929_4902_1_633

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_739 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_727

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_742 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec73929_4902_1_738

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_750 :
    Nat :=
  Nat.add ec73929_4902_1_455 ec73929_4902_1_646

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_751 :
    Nat :=
  Nat.add ec73929_4902_1_560 ec73929_4902_1_555

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_752 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_215) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_215 (ec73929_4902_1_9 B) (ec73929_4902_1_709 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_753 :
    Nat :=
  ec73929_4902_1_53 ec73929_4902_1_751

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_754 :
    Nat :=
  ec73929_4902_1_33 ec73929_4902_1_750

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_755 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_169) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_169 B (ec73929_4902_1_723 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_756 :
    Nat :=
  Nat.add ec73929_4902_1_480 ec73929_4902_1_663

omit g [Fact p.Prime] in
theorem ec73929_4902_1_757 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 ec73929_4902_1_87 ec73929_4902_1_346 :=
  ec73929_4902_1_508 ec73929_4902_1_87 ec73929_4902_1_72 ec73929_4902_1_346 ec73929_4902_1_505

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_760 :
    Nat :=
  Nat.add ec73929_4902_1_582 ec73929_4902_1_576

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_761 :
    Nat :=
  Nat.add ec73929_4902_1_685 ec73929_4902_1_469

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_766 :
    Nat :=
  Nat.add ec73929_4902_1_535 ec73929_4902_1_653

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_767 :
    Nat :=
  Nat.add ec73929_4902_1_630 ec73929_4902_1_580

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_768 :
    Nat :=
  Nat.add ec73929_4902_1_465 ec73929_4902_1_694

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_769 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_761

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_771 :
    Nat :=
  Nat.add ec73929_4902_1_494 ec73929_4902_1_683

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_773 :
    Nat :=
  ec73929_4902_1_53 ec73929_4902_1_767

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_774 :
    Nat :=
  ec73929_4902_1_33 ec73929_4902_1_766

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_775 :
    Nat :=
  Nat.add ec73929_4902_1_556 ec73929_4902_1_650

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_777 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_220) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_220 (ec73929_4902_1_242 B K) (ec73929_4902_1_733 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_778 :
    Nat :=
  ec73929_4902_1_21 ec73929_4902_1_771

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_780 :
    Nat :=
  ec73929_4902_1_21 ec73929_4902_1_775

omit g [Fact p.Prime] in
theorem ec73929_4902_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 ec73929_4902_1_50 ec73929_4902_1_227 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 ec73929_4902_1_50 ec73929_4902_1_352 ec73929_4902_1_227 ec73929_4902_1_530

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_785 :
    Nat :=
  Nat.add ec73929_4902_1_527 ec73929_4902_1_702

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_787 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_785

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_790 :
    Nat :=
  Nat.add ec73929_4902_1_732 ec73929_4902_1_524

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_791 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_206) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_206 (ec73929_4902_1_345 B) (ec73929_4902_1_755 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_797 :
    Nat :=
  ec73929_4902_1_54 ec73929_4902_1_790

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_802 :
    Nat :=
  Nat.add ec73929_4902_1_648 ec73929_4902_1_682

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_805 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_263) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_263 (ec73929_4902_1_433 B K) (ec73929_4902_1_752 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_806 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 ec73929_4902_1_126 ec73929_4902_1_432 :=
  ec73929_4902_1_584 ec73929_4902_1_126 ec73929_4902_1_61 ec73929_4902_1_432 ec73929_4902_1_578

omit g [Fact p.Prime] in
theorem ec73929_4902_1_807 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) ec73929_4902_1_100 (ec73929_4902_1_343 B) :=
  fun (B : Real) ↦ ec73929_4902_1_588 B ec73929_4902_1_100 (ec73929_4902_1_345 B) (ec73929_4902_1_343 B) (ec73929_4902_1_575 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_808 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_276) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_276 (ec73929_4902_1_64 B) (ec73929_4902_1_791 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_811 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 ec73929_4902_1_86 ec73929_4902_1_484 :=
  ec73929_4902_1_607 ec73929_4902_1_86 ec73929_4902_1_72 ec73929_4902_1_484 ec73929_4902_1_615

omit g [Fact p.Prime] in
theorem ec73929_4902_1_812 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 ec73929_4902_1_88 ec73929_4902_1_486 :=
  ec73929_4902_1_603 ec73929_4902_1_88 ec73929_4902_1_58 ec73929_4902_1_486 ec73929_4902_1_610

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_813 :
    Nat :=
  Nat.add ec73929_4902_1_760 ec73929_4902_1_559

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_816 :
    Nat :=
  ec73929_4902_1_53 ec73929_4902_1_813

omit g [Fact p.Prime] in
theorem ec73929_4902_1_817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 ec73929_4902_1_40 ec73929_4902_1_223 :=
  ec73929_4902_1_508 ec73929_4902_1_40 ec73929_4902_1_61 ec73929_4902_1_223 ec73929_4902_1_757

omit g [Fact p.Prime] in
theorem ec73929_4902_1_818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 ec73929_4902_1_5 ec73929_4902_1_204 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 ec73929_4902_1_5 ec73929_4902_1_478 ec73929_4902_1_204 ec73929_4902_1_634

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_819 :
    Nat :=
  Nat.add ec73929_4902_1_704 ec73929_4902_1_734

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_821 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_296) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_296 (ec73929_4902_1_290 B K) (ec73929_4902_1_808 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_823 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_293) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_293 (ec73929_4902_1_362 B) (ec73929_4902_1_805 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_826 :
    Nat :=
  Nat.add ec73929_4902_1_742 ec73929_4902_1_737

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_827 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_271) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_271 (ec73929_4902_1_637 B K) (ec73929_4902_1_777 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_829 :
    Nat :=
  Nat.add ec73929_4902_1_739 ec73929_4902_1_753

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_830 :
    Nat :=
  Nat.add ec73929_4902_1_778 ec73929_4902_1_699

omit g [Fact p.Prime] in
theorem ec73929_4902_1_834 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) ec73929_4902_1_91 (ec73929_4902_1_342 B) :=
  fun (B : Real) ↦ ec73929_4902_1_669 B ec73929_4902_1_91 ec73929_4902_1_493 (ec73929_4902_1_342 B) (ec73929_4902_1_666 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_835 :
    Nat :=
  Nat.add ec73929_4902_1_714 ec73929_4902_1_773

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_836 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_325) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_325 (ec73929_4902_1_47 K) (ec73929_4902_1_821 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 ec73929_4902_1_91 ec73929_4902_1_574 :=
  ec73929_4902_1_672 ec73929_4902_1_91 ec73929_4902_1_63 ec73929_4902_1_574 ec73929_4902_1_675

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_838 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_305) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_305 (ec73929_4902_1_64 B) (ec73929_4902_1_827 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_839 :
    Nat :=
  Nat.add ec73929_4902_1_754 ec73929_4902_1_768

omit g [Fact p.Prime] in
theorem ec73929_4902_1_840 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) ec73929_4902_1_35 ec73929_4902_1_221 :=
  fun (B : Real) ↦ ec73929_4902_1_588 B ec73929_4902_1_35 (ec73929_4902_1_9 B) ec73929_4902_1_221 (ec73929_4902_1_807 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_841 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_323) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_323 (ec73929_4902_1_345 B) (ec73929_4902_1_823 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_843 :
    Nat :=
  Nat.add ec73929_4902_1_715 ec73929_4902_1_797

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_844 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_340) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) ec73929_4902_1_340 (ec73929_4902_1_115 B) (ec73929_4902_1_836 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_845 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 ec73929_4902_1_84 ec73929_4902_1_349 :=
  ec73929_4902_1_584 ec73929_4902_1_84 ec73929_4902_1_58 ec73929_4902_1_349 ec73929_4902_1_806

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_846 :
    Nat :=
  Nat.add ec73929_4902_1_769 ec73929_4902_1_787

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_849 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_324) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_324 (ec73929_4902_1_290 B K) (ec73929_4902_1_838 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_850 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 ec73929_4902_1_28 ec73929_4902_1_222 :=
  ec73929_4902_1_603 ec73929_4902_1_28 ec73929_4902_1_352 ec73929_4902_1_222 ec73929_4902_1_812

omit g [Fact p.Prime] in
theorem ec73929_4902_1_852 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 ec73929_4902_1_41 ec73929_4902_1_234 :=
  ec73929_4902_1_607 ec73929_4902_1_41 ec73929_4902_1_352 ec73929_4902_1_234 ec73929_4902_1_811

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_856 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_868 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) ec73929_4902_1_125 ec73929_4902_1_563 :=
  fun (B : Real) ↦ ec73929_4902_1_724 B ec73929_4902_1_125 (ec73929_4902_1_345 B) ec73929_4902_1_563 (ec73929_4902_1_719 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_869 :
    Nat :=
  Nat.add ec73929_4902_1_774 ec73929_4902_1_802

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_872 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_341) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_341 (ec73929_4902_1_47 K) (ec73929_4902_1_849 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_873 :
    Nat :=
  Nat.add ec73929_4902_1_693 ec73929_4902_1_830

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_874 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_338) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_338 ec73929_4902_1_493 (ec73929_4902_1_841 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_876 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 (ec73929_4902_1_639 B) ec73929_4902_1_25 ec73929_4902_1_233 :=
  fun (B : Real) ↦ ec73929_4902_1_669 B ec73929_4902_1_25 (ec73929_4902_1_9 B) ec73929_4902_1_233 (ec73929_4902_1_834 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_878 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_356) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_356 (ec73929_4902_1_115 B) (ec73929_4902_1_872 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 ec73929_4902_1_18 ec73929_4902_1_208 :=
  ec73929_4902_1_584 ec73929_4902_1_18 ec73929_4902_1_63 ec73929_4902_1_208 ec73929_4902_1_845

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_880 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_354) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_354 ec73929_4902_1_63 (ec73929_4902_1_874 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_883 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 ec73929_4902_1_641 ec73929_4902_1_25 ec73929_4902_1_233 :=
  ec73929_4902_1_672 ec73929_4902_1_25 ec73929_4902_1_493 ec73929_4902_1_233 ec73929_4902_1_837

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_884 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_368) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_368 ec73929_4902_1_58 (ec73929_4902_1_880 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_885 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_371) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) ec73929_4902_1_371 (ec73929_4902_1_392 B) (ec73929_4902_1_878 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_886 :
    Nat :=
  Nat.add ec73929_4902_1_780 ec73929_4902_1_843

omit g [Fact p.Prime] in
theorem ec73929_4902_1_887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4902_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_179 (nat_lit 1)) :=
  ec73929_4902_1_590 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec73929_4902_1_879

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_888 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_383) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_383 ec73929_4902_1_61 (ec73929_4902_1_884 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_889 :
    Nat :=
  Nat.add ec73929_4902_1_816 ec73929_4902_1_835

omit g [Fact p.Prime] in
theorem ec73929_4902_1_890 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_387 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_891 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_892 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_387 (ec73929_4902_1_885 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_893 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_894 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38683855340237057487273808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38683855340237057487273808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_895 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_896 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_897 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_898 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_899 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_901 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_902 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_891 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_904 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) ec73929_4902_1_75 ec73929_4902_1_373 :=
  fun (B : Real) ↦ ec73929_4902_1_724 B ec73929_4902_1_75 ec73929_4902_1_352 ec73929_4902_1_373 (ec73929_4902_1_868 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_905 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_403) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) ec73929_4902_1_403 ec73929_4902_1_72 (ec73929_4902_1_888 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_907 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_908 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_423 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_909 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_910 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_423 (ec73929_4902_1_905 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_911 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2122836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2122836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_423 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_912 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_913 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_914 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_915 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_916 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_917 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_918 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_919 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_920 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_921 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4902_1_907 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_922 :
    Nat :=
  Nat.add ec73929_4902_1_826 ec73929_4902_1_846

omit g [Fact p.Prime] in
theorem ec73929_4902_1_923 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) ec73929_4902_1_352 ec73929_4902_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73929_4902_1_352) (Nat.mul n ec73929_4902_1_461) :=
  fun (B K : Real) ↦ ec73929_4902_1_912 B K ec73929_4902_1_352 ec73929_4902_1_461

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_924 :
    Nat :=
  Nat.add ec73929_4902_1_839 ec73929_4902_1_873

omit g [Fact p.Prime] in
theorem ec73929_4902_1_925 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) ec73929_4902_1_29 ec73929_4902_1_216 :=
  fun (B : Real) ↦ ec73929_4902_1_724 B ec73929_4902_1_29 ec73929_4902_1_140 ec73929_4902_1_216 (ec73929_4902_1_904 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_927 :
    Nat :=
  Nat.add ec73929_4902_1_886 ec73929_4902_1_869

omit g [Fact p.Prime] in
theorem ec73929_4902_1_928 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B)) ec73929_4902_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_182 (nat_lit 1)) :=
  fun (B : Real) ↦ ec73929_4902_1_721 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1379640)) (ec73929_4902_1_925 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_934 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_371 (ec73929_4902_1_878 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_371 (ec73929_4902_1_392 B) (ec73929_4902_1_878 B K) (ec73929_4902_1_892 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_936 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_403 (ec73929_4902_1_888 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_403 ec73929_4902_1_72 (ec73929_4902_1_888 B K) (ec73929_4902_1_910 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_937 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_478 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73929_4902_1_97 ec73929_4902_1_564 (Nat.add ec73929_4902_1_244 ec73929_4902_1_337) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_478 (nat_lit 0) (ec73929_4902_1_117 ec73929_4902_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73929_4902_1_628) (ec73929_4902_1_632 ec73929_4902_1_5 ec73929_4902_1_478 ec73929_4902_1_204 ec73929_4902_1_634) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_628 ec73929_4902_1_244 ec73929_4902_1_337 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_628 ec73929_4902_1_163 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_628 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 (nat_lit 0) ec73929_4902_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73929_4902_1_628) (ec73929_4902_1_631 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4902_1_818) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4902_1_628 ec73929_4902_1_160 ec73929_4902_1_478 ec73929_4902_1_171 ec73929_4902_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4902_1_628 ec73929_4902_1_107 ec73929_4902_1_138 (nat_lit 10000000000) (ec73929_4902_1_632 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4902_1_818)) (ec73929_4902_1_631 ec73929_4902_1_5 ec73929_4902_1_478 ec73929_4902_1_204 ec73929_4902_1_634) ec73929_4902_1_680))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_938 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73929_4902_1_478) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73929_4902_1_478 B (ec73929_4902_1_78 B K H g) ec73929_4902_1_937

omit g [Fact p.Prime] in
theorem ec73929_4902_1_939 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_478 B ec73929_4902_1_937 (ec73929_4902_1_78 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_940 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false B).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec73929_4902_1_939 B K H g))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_941 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4902_1_73) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4902_1_241 B).1 (ec73929_4902_1_939 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_942 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec73929_4902_1_67 B)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4902_1_136 B K).1 (ec73929_4902_1_254 B K H g) ((ec73929_4902_1_3 B).2.1 (ec73929_4902_1_939 B K H g))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_943 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec73929_4902_1_67 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_67 B))) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4902_1_136 B K).2.2.2.2.2.2.2.2.2.2.1 (ec73929_4902_1_942 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_945 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_356 (ec73929_4902_1_872 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_356 (ec73929_4902_1_115 B) (ec73929_4902_1_872 B K) (ec73929_4902_1_934 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_949 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_383 (ec73929_4902_1_884 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_383 ec73929_4902_1_61 (ec73929_4902_1_884 B K) (ec73929_4902_1_936 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_950 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_341 (ec73929_4902_1_849 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_341 (ec73929_4902_1_47 K) (ec73929_4902_1_849 B K) (ec73929_4902_1_945 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_954 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_368 (ec73929_4902_1_880 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_368 ec73929_4902_1_58 (ec73929_4902_1_880 B K) (ec73929_4902_1_949 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_955 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_324 (ec73929_4902_1_838 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_324 (ec73929_4902_1_290 B K) (ec73929_4902_1_838 B K) (ec73929_4902_1_950 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_958 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_354 (ec73929_4902_1_874 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_354 ec73929_4902_1_63 (ec73929_4902_1_874 B K) (ec73929_4902_1_954 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_959 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_305 (ec73929_4902_1_827 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_305 (ec73929_4902_1_64 B) (ec73929_4902_1_827 B K) (ec73929_4902_1_955 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_964 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_271 (ec73929_4902_1_777 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_271 (ec73929_4902_1_637 B K) (ec73929_4902_1_777 B K) (ec73929_4902_1_959 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_965 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_338 (ec73929_4902_1_841 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_338 ec73929_4902_1_493 (ec73929_4902_1_841 B K) (ec73929_4902_1_958 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_966 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387 ec73929_4902_1_220) :=
  fun (B K : Real) ↦ ec73929_4902_1_894 B K ec73929_4902_1_220 (ec73929_4902_1_242 B K) (ec73929_4902_1_733 B K) (ec73929_4902_1_964 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_967 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_220 (ec73929_4902_1_733 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_220 (ec73929_4902_1_242 B K) (ec73929_4902_1_733 B K) (ec73929_4902_1_964 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_968 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_323 (ec73929_4902_1_823 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_323 (ec73929_4902_1_345 B) (ec73929_4902_1_823 B K) (ec73929_4902_1_965 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_969 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_177 (ec73929_4902_1_701 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_177 B (ec73929_4902_1_701 B K) (ec73929_4902_1_967 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_970 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387 ec73929_4902_1_177) :=
  fun (B K : Real) ↦ ec73929_4902_1_894 B K ec73929_4902_1_177 B (ec73929_4902_1_701 B K) (ec73929_4902_1_967 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_971 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_293 (ec73929_4902_1_805 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_293 (ec73929_4902_1_362 B) (ec73929_4902_1_805 B K) (ec73929_4902_1_968 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_972 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (ec73929_4902_1_329 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387 ec73929_4902_1_133) :=
  fun (B K : Real) ↦ ec73929_4902_1_894 B K ec73929_4902_1_133 (ec73929_4902_1_329 B) (ec73929_4902_1_585 B K) (ec73929_4902_1_969 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_973 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_133 (ec73929_4902_1_585 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_133 (ec73929_4902_1_329 B) (ec73929_4902_1_585 B K) (ec73929_4902_1_969 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_974 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_95 (ec73929_4902_1_536 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_95 (ec73929_4902_1_9 B) (ec73929_4902_1_536 B K) (ec73929_4902_1_973 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_975 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_263 (ec73929_4902_1_752 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_263 (ec73929_4902_1_433 B K) (ec73929_4902_1_752 B K) (ec73929_4902_1_971 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_976 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) ec73929_4902_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_387 ec73929_4902_1_6) :=
  fun (B K : Real) ↦ ec73929_4902_1_894 B K ec73929_4902_1_6 ec73929_4902_1_107 (ec73929_4902_1_466 B K) (ec73929_4902_1_974 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_977 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) ec73929_4902_1_6 (ec73929_4902_1_466 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_893 B K ec73929_4902_1_6 ec73929_4902_1_107 (ec73929_4902_1_466 B K) (ec73929_4902_1_974 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_978 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)) (ec73929_4902_1_9 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_423 ec73929_4902_1_215) :=
  fun (B K : Real) ↦ ec73929_4902_1_908 B K ec73929_4902_1_215 (ec73929_4902_1_9 B) (ec73929_4902_1_709 B K) (ec73929_4902_1_975 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_979 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_215 (ec73929_4902_1_709 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_215 (ec73929_4902_1_9 B) (ec73929_4902_1_709 B K) (ec73929_4902_1_975 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_980 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73929_4902_1_107) (Nat.mul (nat_lit 1048576) ec73929_4902_1_420) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_891 B K) ec73929_4902_1_107 ec73929_4902_1_420 (nat_lit 1048576) (ec73929_4902_1_976 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_981 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_165 (ec73929_4902_1_656 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_165 (ec73929_4902_1_115 B) (ec73929_4902_1_656 B K) (ec73929_4902_1_979 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_982 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_121 (ec73929_4902_1_624 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_121 (ec73929_4902_1_47 K) (ec73929_4902_1_624 B K) (ec73929_4902_1_981 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_983 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_83 ec73929_4902_1_485 :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_83 (ec73929_4902_1_290 B K) ec73929_4902_1_485 (ec73929_4902_1_982 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_984 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) ec73929_4902_1_51 ec73929_4902_1_211 :=
  fun (B K : Real) ↦ ec73929_4902_1_909 B K ec73929_4902_1_51 ec73929_4902_1_352 ec73929_4902_1_211 (ec73929_4902_1_983 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_985 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4902_1_352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_423 ec73929_4902_1_51) :=
  fun (B K : Real) ↦ ec73929_4902_1_911 B K ec73929_4902_1_51 ec73929_4902_1_352 ec73929_4902_1_211 (ec73929_4902_1_983 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_986 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K)) ec73929_4902_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_423 ec73929_4902_1_51) :=
  fun (B K : Real) ↦ ec73929_4902_1_908 B K ec73929_4902_1_51 ec73929_4902_1_352 ec73929_4902_1_211 (ec73929_4902_1_983 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_579 (Nat.add ec73929_4902_1_462 ec73929_4902_1_713) (Bool.or Bool.true Bool.true) :=
  ec73929_4902_1_595 ec73929_4902_1_462 ec73929_4902_1_713 Bool.true Bool.true (ec73929_4902_1_600 ec73929_4902_1_440 Bool.true (nat_lit 12799) (ec73929_4902_1_599 ec73929_4902_1_139 ec73929_4902_1_104 ec73929_4902_1_288 ec73929_4902_1_316 (ec73929_4902_1_664 (nat_lit 69) ec73929_4902_1_887) (ec73929_4902_1_591 ec73929_4902_1_58 ec73929_4902_1_302 (nat_lit 100) (ec73929_4902_1_583 ec73929_4902_1_84 ec73929_4902_1_58 ec73929_4902_1_349 ec73929_4902_1_806)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec73929_4902_1_129 ec73929_4902_1_553 (Nat.add ec73929_4902_1_376 ec73929_4902_1_410) ec73929_4902_1_139 ec73929_4902_1_104 (Nat.mul (nat_lit 69) ec73929_4902_1_162) (Nat.mul (nat_lit 100) ec73929_4902_1_278) (ec73929_4902_1_626 ec73929_4902_1_107 ec73929_4902_1_162 (nat_lit 69) (ec73929_4902_1_601 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec73929_4902_1_850)) (ec73929_4902_1_620 ec73929_4902_1_58 ec73929_4902_1_278 (nat_lit 100) (ec73929_4902_1_608 ec73929_4902_1_88 ec73929_4902_1_58 ec73929_4902_1_486 ec73929_4902_1_610)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_611 ec73929_4902_1_376 ec73929_4902_1_410 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_611 ec73929_4902_1_139 ec73929_4902_1_366 ec73929_4902_1_217 ec73929_4902_1_257 (ec73929_4902_1_620 ec73929_4902_1_107 ec73929_4902_1_176 (nat_lit 69) (ec73929_4902_1_608 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec73929_4902_1_850)) (ec73929_4902_1_626 ec73929_4902_1_352 ec73929_4902_1_237 (nat_lit 100) (ec73929_4902_1_601 ec73929_4902_1_28 ec73929_4902_1_352 ec73929_4902_1_222 ec73929_4902_1_812)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_611 ec73929_4902_1_375 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4902_1_611 ec73929_4902_1_352 ec73929_4902_1_58 ec73929_4902_1_239 ec73929_4902_1_281 (ec73929_4902_1_608 ec73929_4902_1_28 ec73929_4902_1_352 ec73929_4902_1_222 ec73929_4902_1_812) (ec73929_4902_1_601 ec73929_4902_1_88 ec73929_4902_1_58 ec73929_4902_1_486 ec73929_4902_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec73929_4902_1_595 ec73929_4902_1_479 ec73929_4902_1_565 Bool.true Bool.false (ec73929_4902_1_600 ec73929_4902_1_458 Bool.true (nat_lit 99) (ec73929_4902_1_599 ec73929_4902_1_161 ec73929_4902_1_108 ec73929_4902_1_272 ec73929_4902_1_334 (ec73929_4902_1_664 (nat_lit 20493) ec73929_4902_1_887) (ec73929_4902_1_591 ec73929_4902_1_61 ec73929_4902_1_318 (nat_lit 1280) (ec73929_4902_1_583 ec73929_4902_1_126 ec73929_4902_1_61 ec73929_4902_1_432 ec73929_4902_1_578)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec73929_4902_1_135 ec73929_4902_1_439 (Nat.add ec73929_4902_1_428 ec73929_4902_1_429) ec73929_4902_1_161 ec73929_4902_1_108 (Nat.mul (nat_lit 20493) ec73929_4902_1_173) (Nat.mul (nat_lit 1280) ec73929_4902_1_240) (ec73929_4902_1_511 ec73929_4902_1_107 ec73929_4902_1_173 (nat_lit 20493) (ec73929_4902_1_504 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec73929_4902_1_817)) (ec73929_4902_1_512 ec73929_4902_1_61 ec73929_4902_1_240 (nat_lit 1280) (ec73929_4902_1_507 ec73929_4902_1_40 ec73929_4902_1_61 ec73929_4902_1_223 ec73929_4902_1_757)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_502 ec73929_4902_1_428 ec73929_4902_1_429 Bool.true Bool.false (ec73929_4902_1_514 ec73929_4902_1_401 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_502 ec73929_4902_1_161 ec73929_4902_1_109 ec73929_4902_1_209 ec73929_4902_1_301 (ec73929_4902_1_512 ec73929_4902_1_107 ec73929_4902_1_164 (nat_lit 20493) (ec73929_4902_1_507 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec73929_4902_1_817)) (ec73929_4902_1_511 ec73929_4902_1_72 ec73929_4902_1_277 (nat_lit 12800) (ec73929_4902_1_504 ec73929_4902_1_87 ec73929_4902_1_72 ec73929_4902_1_346 ec73929_4902_1_505)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec73929_4902_1_127 ec73929_4902_1_552 (Nat.add ec73929_4902_1_411 ec73929_4902_1_448) ec73929_4902_1_161 ec73929_4902_1_109 (Nat.mul (nat_lit 20493) ec73929_4902_1_181) (Nat.mul (nat_lit 12800) ec73929_4902_1_280) (ec73929_4902_1_621 ec73929_4902_1_107 ec73929_4902_1_181 (nat_lit 20493) (ec73929_4902_1_617 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec73929_4902_1_852)) (ec73929_4902_1_625 ec73929_4902_1_72 ec73929_4902_1_280 (nat_lit 12800) (ec73929_4902_1_602 ec73929_4902_1_86 ec73929_4902_1_72 ec73929_4902_1_484 ec73929_4902_1_615)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_605 ec73929_4902_1_411 ec73929_4902_1_448 Bool.true Bool.false (ec73929_4902_1_623 ec73929_4902_1_384 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_605 ec73929_4902_1_139 ec73929_4902_1_366 ec73929_4902_1_232 ec73929_4902_1_261 (ec73929_4902_1_625 ec73929_4902_1_107 ec73929_4902_1_172 (nat_lit 69) (ec73929_4902_1_602 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec73929_4902_1_852)) (ec73929_4902_1_621 ec73929_4902_1_352 ec73929_4902_1_228 (nat_lit 100) (ec73929_4902_1_617 ec73929_4902_1_41 ec73929_4902_1_352 ec73929_4902_1_234 ec73929_4902_1_811)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec73929_4902_1_623 ec73929_4902_1_416 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73929_4902_1_605 ec73929_4902_1_369 ec73929_4902_1_110 ec73929_4902_1_284 ec73929_4902_1_295 (ec73929_4902_1_625 ec73929_4902_1_352 ec73929_4902_1_205 (nat_lit 594) (ec73929_4902_1_602 ec73929_4902_1_41 ec73929_4902_1_352 ec73929_4902_1_234 ec73929_4902_1_811)) (ec73929_4902_1_621 ec73929_4902_1_72 ec73929_4902_1_262 (nat_lit 256) (ec73929_4902_1_617 ec73929_4902_1_86 ec73929_4902_1_72 ec73929_4902_1_484 ec73929_4902_1_615)) ec73929_4902_1_255)))))) (ec73929_4902_1_514 ec73929_4902_1_407 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4902_1_502 ec73929_4902_1_113 ec73929_4902_1_61 ec73929_4902_1_299 ec73929_4902_1_224 (ec73929_4902_1_512 ec73929_4902_1_72 ec73929_4902_1_267 (nat_lit 10) (ec73929_4902_1_507 ec73929_4902_1_87 ec73929_4902_1_72 ec73929_4902_1_346 ec73929_4902_1_505)) (ec73929_4902_1_504 ec73929_4902_1_40 ec73929_4902_1_61 ec73929_4902_1_223 ec73929_4902_1_757) ec73929_4902_1_144)))))) (ec73929_4902_1_600 ec73929_4902_1_557 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4902_1_579 ec73929_4902_1_236 ec73929_4902_1_63 ec73929_4902_1_474 ec73929_4902_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec73929_4902_1_579 ec73929_4902_1_114 ec73929_4902_1_61 ec73929_4902_1_315 ec73929_4902_1_321 (ec73929_4902_1_597 ec73929_4902_1_58 ec73929_4902_1_306 (nat_lit 10) (ec73929_4902_1_590 ec73929_4902_1_84 ec73929_4902_1_58 ec73929_4902_1_349 ec73929_4902_1_806)) (ec73929_4902_1_590 ec73929_4902_1_126 ec73929_4902_1_61 ec73929_4902_1_432 ec73929_4902_1_578)) (ec73929_4902_1_583 ec73929_4902_1_18 ec73929_4902_1_63 ec73929_4902_1_208 ec73929_4902_1_845) ec73929_4902_1_251)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_988 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add (nat_lit 0) ec73929_4902_1_434) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_914 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 (nat_lit 0) ec73929_4902_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4902_1_907 B K)) (ec73929_4902_1_908 B K (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2122836)) (ec73929_4902_1_984 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_989 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add (nat_lit 0) ec73929_4902_1_434) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_988 B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g [Fact p.Prime] in
theorem ec73929_4902_1_990 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) ec73929_4902_1_366 ec73929_4902_1_471 → @LT.lt.{0} Real Real.instLT ec73929_4902_1_139 ec73929_4902_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_459 ec73929_4902_1_471) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_914 B K ec73929_4902_1_139 ec73929_4902_1_366 ec73929_4902_1_459 ec73929_4902_1_471 (ec73929_4902_1_916 B K ec73929_4902_1_107 ec73929_4902_1_441 (nat_lit 69) (ec73929_4902_1_911 B K (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2122836)) (ec73929_4902_1_984 B K)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_991 :
    ∀ (B K : Real), @Eq.{1} Real ec73929_4902_1_63 ec73929_4902_1_236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_760 ec73929_4902_1_559) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_920 B K ec73929_4902_1_236 ec73929_4902_1_63 ec73929_4902_1_760 ec73929_4902_1_559 (ec73929_4902_1_921 B K ec73929_4902_1_114 ec73929_4902_1_61 ec73929_4902_1_582 ec73929_4902_1_576 (ec73929_4902_1_916 B K ec73929_4902_1_58 ec73929_4902_1_569 (nat_lit 10) (ec73929_4902_1_911 B K ec73929_4902_1_368 ec73929_4902_1_58 (ec73929_4902_1_880 B K) (ec73929_4902_1_949 B K))) (ec73929_4902_1_911 B K ec73929_4902_1_383 ec73929_4902_1_61 (ec73929_4902_1_884 B K) (ec73929_4902_1_936 B K))) (ec73929_4902_1_908 B K ec73929_4902_1_354 ec73929_4902_1_63 (ec73929_4902_1_874 B K) (ec73929_4902_1_954 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_993 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_760 ec73929_4902_1_559) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_991 B K ec73929_4902_1_251

omit g [Fact p.Prime] in
theorem ec73929_4902_1_994 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_830 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_693 ec73929_4902_1_830) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_901 B K ec73929_4902_1_693 ec73929_4902_1_830 Bool.false Bool.false (ec73929_4902_1_896 B K ec73929_4902_1_684 Bool.false (nat_lit 262143) (ec73929_4902_1_895 B K B (ec73929_4902_1_64 B) ec73929_4902_1_473 ec73929_4902_1_515 (ec73929_4902_1_890 B K ec73929_4902_1_177 B (ec73929_4902_1_701 B K) (ec73929_4902_1_967 B K)) (ec73929_4902_1_894 B K ec73929_4902_1_305 (ec73929_4902_1_64 B) (ec73929_4902_1_827 B K) (ec73929_4902_1_955 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_995 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 262143)) ec73929_4902_1_790) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_896 B K ec73929_4902_1_790 Bool.false (nat_lit 262143) (ec73929_4902_1_895 B K (ec73929_4902_1_201 B K) (ec73929_4902_1_290 B K) ec73929_4902_1_732 ec73929_4902_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4902_1_891 B K) (ec73929_4902_1_47 K) (ec73929_4902_1_115 B) ec73929_4902_1_543 ec73929_4902_1_550 (ec73929_4902_1_890 B K ec73929_4902_1_341 (ec73929_4902_1_47 K) (ec73929_4902_1_849 B K) (ec73929_4902_1_945 B K)) (ec73929_4902_1_890 B K ec73929_4902_1_356 (ec73929_4902_1_115 B) (ec73929_4902_1_872 B K) (ec73929_4902_1_934 B K))) (ec73929_4902_1_894 B K ec73929_4902_1_324 (ec73929_4902_1_290 B K) (ec73929_4902_1_838 B K) (ec73929_4902_1_950 B K)) (ec73929_4902_1_943 B K H g))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_996 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 142208)) ec73929_4902_1_452) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_452 Bool.true (nat_lit 142208) (ec73929_4902_1_989 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_997 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec73929_4902_1_813) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_813 Bool.false (nat_lit 6399) (ec73929_4902_1_993 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1000 :
    @LT.lt.{0} Real Real.instLT ec73929_4902_1_158 ec73929_4902_1_106 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec73929_4902_1_179 ec73929_4902_1_528 (Nat.add ec73929_4902_1_462 ec73929_4902_1_713) ec73929_4902_1_158 ec73929_4902_1_106 (Nat.mul (nat_lit 5865) ec73929_4902_1_226) (Nat.mul (nat_lit 256) ec73929_4902_1_286) (ec73929_4902_1_591 ec73929_4902_1_107 ec73929_4902_1_226 (nat_lit 5865) (ec73929_4902_1_583 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec73929_4902_1_879)) (ec73929_4902_1_597 ec73929_4902_1_63 ec73929_4902_1_286 (nat_lit 256) (ec73929_4902_1_590 ec73929_4902_1_18 ec73929_4902_1_63 ec73929_4902_1_208 ec73929_4902_1_845)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec73929_4902_1_987

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1001 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_663 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_480 ec73929_4902_1_663) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_480 ec73929_4902_1_663 Bool.true Bool.true (ec73929_4902_1_996 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1002 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_362 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73929_4902_1_345 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_537 ec73929_4902_1_547) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_913 B K (ec73929_4902_1_362 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73929_4902_1_345 B)) ec73929_4902_1_537 ec73929_4902_1_547 (ec73929_4902_1_911 B K ec73929_4902_1_293 (ec73929_4902_1_362 B) (ec73929_4902_1_805 B K) (ec73929_4902_1_968 B K)) (ec73929_4902_1_911 B K ec73929_4902_1_323 (ec73929_4902_1_345 B) (ec73929_4902_1_823 B K) (ec73929_4902_1_965 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1003 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_537 ec73929_4902_1_547) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1002 B K (ec73929_4902_1_348 B).1

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1004 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec73929_4902_1_344 B) (ec73929_4902_1_242 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_468 ec73929_4902_1_489) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_902 B K (ec73929_4902_1_344 B) (ec73929_4902_1_242 B K) ec73929_4902_1_468 ec73929_4902_1_489 (ec73929_4902_1_898 B K (ec73929_4902_1_329 B) ec73929_4902_1_450 (nat_lit 4) (ec73929_4902_1_890 B K ec73929_4902_1_133 (ec73929_4902_1_329 B) (ec73929_4902_1_585 B K) (ec73929_4902_1_969 B K))) (ec73929_4902_1_966 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1005 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_329 B) B) (Nat.add ec73929_4902_1_460 ec73929_4902_1_467) :=
  fun (B K : Real) ↦ ec73929_4902_1_897 B K (ec73929_4902_1_329 B) B ec73929_4902_1_460 ec73929_4902_1_467 (ec73929_4902_1_972 B K) (ec73929_4902_1_970 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1007 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec73929_4902_1_369 ec73929_4902_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_472 ec73929_4902_1_633) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_918 B K ec73929_4902_1_369 ec73929_4902_1_110 ec73929_4902_1_472 ec73929_4902_1_633 (ec73929_4902_1_916 B K ec73929_4902_1_352 ec73929_4902_1_449 (nat_lit 594) (ec73929_4902_1_985 B K)) (ec73929_4902_1_912 B K ec73929_4902_1_72 ec73929_4902_1_606 (nat_lit 256) (ec73929_4902_1_908 B K ec73929_4902_1_403 ec73929_4902_1_72 (ec73929_4902_1_888 B K) (ec73929_4902_1_910 B K)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1008 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_472 ec73929_4902_1_633) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1007 B K ec73929_4902_1_255

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1009 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec73929_4902_1_493 (ec73929_4902_1_9 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_558 ec73929_4902_1_509) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_918 B K ec73929_4902_1_493 (ec73929_4902_1_9 B) ec73929_4902_1_558 ec73929_4902_1_509 (ec73929_4902_1_911 B K ec73929_4902_1_338 ec73929_4902_1_493 (ec73929_4902_1_841 B K) (ec73929_4902_1_958 B K)) (ec73929_4902_1_978 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1010 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_816 ec73929_4902_1_835) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_816 ec73929_4902_1_835 Bool.false Bool.false (ec73929_4902_1_997 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1012 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 3199)) ec73929_4902_1_727) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_727 Bool.false (nat_lit 3199) (ec73929_4902_1_1003 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1014 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_676 (Nat.add ec73929_4902_1_218 ec73929_4902_1_304) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_676 ec73929_4902_1_158 ec73929_4902_1_106 ec73929_4902_1_218 ec73929_4902_1_304 (ec73929_4902_1_678 ec73929_4902_1_107 ec73929_4902_1_166 (nat_lit 5865) (ec73929_4902_1_673 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec73929_4902_1_883)) (ec73929_4902_1_679 ec73929_4902_1_63 ec73929_4902_1_270 (nat_lit 256) (ec73929_4902_1_677 ec73929_4902_1_91 ec73929_4902_1_63 ec73929_4902_1_574 ec73929_4902_1_675)) ec73929_4902_1_1000

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1016 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 249)) ec73929_4902_1_738) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_738 Bool.false (nat_lit 249) (ec73929_4902_1_1008 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1017 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_242 B K) ec73929_4902_1_146) (Nat.add ec73929_4902_1_489 ec73929_4902_1_435) :=
  fun (B K : Real) ↦ ec73929_4902_1_897 B K (ec73929_4902_1_242 B K) ec73929_4902_1_146 ec73929_4902_1_489 ec73929_4902_1_435 (ec73929_4902_1_966 B K) (ec73929_4902_1_980 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1018 :
    ∀ (B K : Real), @Eq.{1} Real ec73929_4902_1_58 ec73929_4902_1_352 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_449 ec73929_4902_1_566) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_920 B K ec73929_4902_1_352 ec73929_4902_1_58 ec73929_4902_1_449 ec73929_4902_1_566 (ec73929_4902_1_985 B K) (ec73929_4902_1_908 B K ec73929_4902_1_368 ec73929_4902_1_58 (ec73929_4902_1_880 B K) (ec73929_4902_1_949 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1019 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_449 ec73929_4902_1_566) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1018 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1020 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_676 ec73929_4902_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_676 (Nat.add ec73929_4902_1_398 ec73929_4902_1_414) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4902_1_676 ec73929_4902_1_398 ec73929_4902_1_414 Bool.true Bool.false ec73929_4902_1_1014

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1022 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_753 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_739 ec73929_4902_1_753) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_739 ec73929_4902_1_753 Bool.false Bool.false (ec73929_4902_1_1012 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1023 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec73929_4902_1_146) (Nat.add ec73929_4902_1_467 ec73929_4902_1_435) :=
  fun (B K : Real) ↦ ec73929_4902_1_897 B K B ec73929_4902_1_146 ec73929_4902_1_467 ec73929_4902_1_435 (ec73929_4902_1_970 B K) (ec73929_4902_1_980 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1024 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 63999)) ec73929_4902_1_711) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_711 Bool.false (nat_lit 63999) (ec73929_4902_1_1019 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1025 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_737 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_742 ec73929_4902_1_737) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_742 ec73929_4902_1_737 Bool.false Bool.false (ec73929_4902_1_1016 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1026 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_345 B) (ec73929_4902_1_94 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_525 ec73929_4902_1_546) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_920 B K (ec73929_4902_1_94 B) (ec73929_4902_1_345 B) ec73929_4902_1_525 ec73929_4902_1_546 (ec73929_4902_1_916 B K (ec73929_4902_1_9 B) ec73929_4902_1_517 (nat_lit 3) (ec73929_4902_1_911 B K ec73929_4902_1_215 (ec73929_4902_1_9 B) (ec73929_4902_1_709 B K) (ec73929_4902_1_975 B K))) (ec73929_4902_1_908 B K ec73929_4902_1_323 (ec73929_4902_1_345 B) (ec73929_4902_1_823 B K) (ec73929_4902_1_965 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1027 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_525 ec73929_4902_1_546) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1026 B K (ec73929_4902_1_253 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1028 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_392 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_329 B) B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_556 ec73929_4902_1_650) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_899 B K (ec73929_4902_1_392 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_329 B) B) ec73929_4902_1_556 ec73929_4902_1_650 (ec73929_4902_1_890 B K ec73929_4902_1_371 (ec73929_4902_1_392 B) (ec73929_4902_1_878 B K) (ec73929_4902_1_892 B K)) (ec73929_4902_1_1005 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1029 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_556 ec73929_4902_1_650) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1028 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73929_4902_1_329 B) B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1030 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73929_4902_1_676 (Nat.add ec73929_4902_1_398 ec73929_4902_1_414) (Bool.or Bool.true Bool.false) :=
  ec73929_4902_1_1020 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4902_1_676 ec73929_4902_1_374 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4902_1_676 ec73929_4902_1_63 ec73929_4902_1_493 ec73929_4902_1_258 ec73929_4902_1_231 (ec73929_4902_1_673 ec73929_4902_1_91 ec73929_4902_1_63 ec73929_4902_1_574 ec73929_4902_1_675) (ec73929_4902_1_677 ec73929_4902_1_25 ec73929_4902_1_493 ec73929_4902_1_233 ec73929_4902_1_837) ec73929_4902_1_657))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1031 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT ec73929_4902_1_143 (ec73929_4902_1_329 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_442 ec73929_4902_1_460) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_902 B K ec73929_4902_1_143 (ec73929_4902_1_329 B) ec73929_4902_1_442 ec73929_4902_1_460 (ec73929_4902_1_898 B K ec73929_4902_1_107 ec73929_4902_1_426 (nat_lit 18446744073709551616) (ec73929_4902_1_890 B K ec73929_4902_1_6 ec73929_4902_1_107 (ec73929_4902_1_466 B K) (ec73929_4902_1_974 B K))) (ec73929_4902_1_972 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1033 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_558 ec73929_4902_1_509) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1009 B K (ec73929_4902_1_938 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1034 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 3199)) ec73929_4902_1_716) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_716 Bool.false (nat_lit 3199) (ec73929_4902_1_1027 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1035 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_714 ec73929_4902_1_773) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_714 ec73929_4902_1_773 Bool.false Bool.false (ec73929_4902_1_1024 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1036 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_637 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_392 B) (ec73929_4902_1_424 B K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_494 ec73929_4902_1_683) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_899 B K (ec73929_4902_1_637 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_392 B) (ec73929_4902_1_424 B K)) ec73929_4902_1_494 ec73929_4902_1_683 (ec73929_4902_1_890 B K ec73929_4902_1_271 (ec73929_4902_1_637 B K) (ec73929_4902_1_777 B K) (ec73929_4902_1_959 B K)) (ec73929_4902_1_897 B K (ec73929_4902_1_392 B) (ec73929_4902_1_424 B K) ec73929_4902_1_554 ec73929_4902_1_408 (ec73929_4902_1_894 B K ec73929_4902_1_371 (ec73929_4902_1_392 B) (ec73929_4902_1_878 B K) (ec73929_4902_1_892 B K)) (ec73929_4902_1_894 B K (nat_lit 1) (ec73929_4902_1_424 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38683855340237057487273808)) (ec73929_4902_1_977 B K)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1037 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_494 ec73929_4902_1_683) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1036 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73929_4902_1_392 B) (ec73929_4902_1_415 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1039 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 262139)) ec73929_4902_1_775) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_896 B K ec73929_4902_1_775 Bool.false (nat_lit 262139) (ec73929_4902_1_1029 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1040 :
    ∀ (B K : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (Nat.add (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec73929_4902_1_399) ec73929_4902_1_489)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) s → @LE.le.{0} Real Real.instLE (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_424 B K)) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K) (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_424 B K)) ec73929_4902_1_489 (Nat.mul (nat_lit 4) ec73929_4902_1_399) (ec73929_4902_1_966 B K) (ec73929_4902_1_898 B K (ec73929_4902_1_424 B K) ec73929_4902_1_399 (nat_lit 4) (ec73929_4902_1_890 B K (nat_lit 1) (ec73929_4902_1_424 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38683855340237057487273808)) (ec73929_4902_1_977 B K)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1041 :
    ∀ (B K : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (Nat.add (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) (Nat.mul (Nat.succ (nat_lit 65534)) (Nat.add (Nat.mul (nat_lit 4) ec73929_4902_1_399) ec73929_4902_1_489)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) s → @LE.le.{0} Real Real.instLE (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_424 B K)) :=
  fun (B K : Real) ↦ ec73929_4902_1_1040 B K (nat_lit 65534)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1042 :
    ∀ (B K : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) s → @LE.le.{0} Real Real.instLE (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_424 B K)) :=
  fun (B K : Real) ↦ ec73929_4902_1_1041 B K (@Eq.refl.{1} Bool Bool.true)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1043 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38683855340237057487273808) ec73929_4902_1_387 (ec73929_4902_1_885 B K)) (Nat.add ec73929_4902_1_924 ec73929_4902_1_927) Bool.true → @LE.le.{0} Real Real.instLE (ec73929_4902_1_242 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_424 B K)) :=
  fun (B K : Real) ↦ ec73929_4902_1_1042 B K Bool.true

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1044 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec73929_4902_1_717) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_919 B K ec73929_4902_1_717 Bool.false (nat_lit 6399) (ec73929_4902_1_1033 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1046 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 262139)) ec73929_4902_1_771) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_896 B K ec73929_4902_1_771 Bool.false (nat_lit 262139) (ec73929_4902_1_1037 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1047 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_47 K) (ec73929_4902_1_362 B)) (Nat.add ec73929_4902_1_490 ec73929_4902_1_539) :=
  fun (B K : Real) ↦ ec73929_4902_1_917 B K (ec73929_4902_1_47 K) (ec73929_4902_1_362 B) ec73929_4902_1_490 ec73929_4902_1_539 (ec73929_4902_1_908 B K ec73929_4902_1_121 (ec73929_4902_1_47 K) (ec73929_4902_1_624 B K) (ec73929_4902_1_981 B K)) (ec73929_4902_1_908 B K ec73929_4902_1_293 (ec73929_4902_1_362 B) (ec73929_4902_1_805 B K) (ec73929_4902_1_968 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1049 :
    @LT.lt.{0} Real Real.instLT ec73929_4902_1_158 ec73929_4902_1_503 :=
  ec73929_4902_1_183 ec73929_4902_1_641 ec73929_4902_1_596 ec73929_4902_1_158 ec73929_4902_1_503 ec73929_4902_1_203 ec73929_4902_1_283 (ec73929_4902_1_679 ec73929_4902_1_107 ec73929_4902_1_178 (nat_lit 5865) (ec73929_4902_1_677 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec73929_4902_1_883)) (ec73929_4902_1_678 ec73929_4902_1_493 ec73929_4902_1_229 (nat_lit 256) (ec73929_4902_1_673 ec73929_4902_1_25 ec73929_4902_1_493 ec73929_4902_1_233 ec73929_4902_1_837)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec73929_4902_1_1030

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1051 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_780 ec73929_4902_1_843) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_901 B K ec73929_4902_1_780 ec73929_4902_1_843 Bool.false Bool.false (ec73929_4902_1_1039 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1053 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_778 ec73929_4902_1_699) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_901 B K ec73929_4902_1_778 ec73929_4902_1_699 Bool.false Bool.false (ec73929_4902_1_1046 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1055 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_115 B) (ec73929_4902_1_66 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_509 ec73929_4902_1_495) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_920 B K (ec73929_4902_1_66 B) (ec73929_4902_1_115 B) ec73929_4902_1_509 ec73929_4902_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_4902_1_907 B K) (ec73929_4902_1_9 B) ec73929_4902_1_509 (ec73929_4902_1_978 B K)) (ec73929_4902_1_908 B K ec73929_4902_1_165 (ec73929_4902_1_115 B) (ec73929_4902_1_656 B K) (ec73929_4902_1_979 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1056 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_509 ec73929_4902_1_495) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1055 B K (ec73929_4902_1_56 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1057 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_667 B) (Nat.add ec73929_4902_1_218 ec73929_4902_1_304) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_667 B) ec73929_4902_1_158 ec73929_4902_1_503 ec73929_4902_1_218 ec73929_4902_1_304 (ec73929_4902_1_674 B ec73929_4902_1_107 ec73929_4902_1_166 (nat_lit 5865) (ec73929_4902_1_665 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec73929_4902_1_876 B))) (ec73929_4902_1_671 B ec73929_4902_1_493 ec73929_4902_1_270 (nat_lit 256) (ec73929_4902_1_668 B ec73929_4902_1_91 ec73929_4902_1_493 (ec73929_4902_1_342 B) (ec73929_4902_1_666 B))) ec73929_4902_1_1049

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1058 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_667 B) ec73929_4902_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_667 B) (Nat.add ec73929_4902_1_398 ec73929_4902_1_414) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_667 B) ec73929_4902_1_398 ec73929_4902_1_414 Bool.true Bool.false (ec73929_4902_1_1057 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1061 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 3199)) ec73929_4902_1_695) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_695 Bool.false (nat_lit 3199) (ec73929_4902_1_1056 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1062 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_47 K) (ec73929_4902_1_115 B))) (Nat.add ec73929_4902_1_488 ec73929_4902_1_497) :=
  fun (B K : Real) ↦ ec73929_4902_1_921 B K (ec73929_4902_1_47 K) (ec73929_4902_1_115 B) ec73929_4902_1_488 ec73929_4902_1_497 (ec73929_4902_1_911 B K ec73929_4902_1_121 (ec73929_4902_1_47 K) (ec73929_4902_1_624 B K) (ec73929_4902_1_981 B K)) (ec73929_4902_1_911 B K ec73929_4902_1_165 (ec73929_4902_1_115 B) (ec73929_4902_1_656 B K) (ec73929_4902_1_979 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1064 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_433 B K) ec73929_4902_1_365) (Nat.add ec73929_4902_1_522 ec73929_4902_1_470) :=
  fun (B K : Real) ↦ ec73929_4902_1_917 B K (ec73929_4902_1_433 B K) ec73929_4902_1_365 ec73929_4902_1_522 ec73929_4902_1_470 (ec73929_4902_1_908 B K ec73929_4902_1_263 (ec73929_4902_1_433 B K) (ec73929_4902_1_752 B K) (ec73929_4902_1_971 B K)) (ec73929_4902_1_923 B K (nat_lit 2) (ec73929_4902_1_986 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1065 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_907 B K) (ec73929_4902_1_290 B K) ec73929_4902_1_469 → @Eq.{1} Real (ec73929_4902_1_290 B K) (ec73929_4902_1_201 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_685 ec73929_4902_1_469) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_920 B K (ec73929_4902_1_201 B K) (ec73929_4902_1_290 B K) ec73929_4902_1_685 ec73929_4902_1_469 (ec73929_4902_1_1062 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1066 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73929_4902_1_290 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_242 B K) ec73929_4902_1_146) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_535 ec73929_4902_1_653) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_902 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73929_4902_1_290 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_242 B K) ec73929_4902_1_146) ec73929_4902_1_535 ec73929_4902_1_653 (ec73929_4902_1_898 B K (ec73929_4902_1_290 B K) ec73929_4902_1_523 (nat_lit 65536) (ec73929_4902_1_890 B K ec73929_4902_1_324 (ec73929_4902_1_290 B K) (ec73929_4902_1_838 B K) (ec73929_4902_1_950 B K))) (ec73929_4902_1_1017 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1067 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_734 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_704 ec73929_4902_1_734) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_704 ec73929_4902_1_734 Bool.false Bool.false (ec73929_4902_1_1061 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1068 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_667 B) (Nat.add ec73929_4902_1_398 ec73929_4902_1_414) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1058 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_667 B) ec73929_4902_1_374 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4902_1_667 B) ec73929_4902_1_493 (ec73929_4902_1_9 B) ec73929_4902_1_258 ec73929_4902_1_231 (ec73929_4902_1_665 B ec73929_4902_1_91 ec73929_4902_1_493 (ec73929_4902_1_342 B) (ec73929_4902_1_666 B)) (ec73929_4902_1_668 B ec73929_4902_1_25 (ec73929_4902_1_9 B) ec73929_4902_1_233 (ec73929_4902_1_834 B)) (ec73929_4902_1_938 B K H g)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1069 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_535 ec73929_4902_1_653) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1066 B K ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec73929_4902_1_242 B K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73929_4902_1_242 B K) (ec73929_4902_1_942 B K H g)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1070 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_715 ec73929_4902_1_797) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_901 B K ec73929_4902_1_715 ec73929_4902_1_797 Bool.false Bool.false (ec73929_4902_1_896 B K ec73929_4902_1_710 Bool.false (nat_lit 262143) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4902_1_891 B K) (ec73929_4902_1_64 B) (ec73929_4902_1_47 K) ec73929_4902_1_510 ec73929_4902_1_540 (ec73929_4902_1_890 B K ec73929_4902_1_305 (ec73929_4902_1_64 B) (ec73929_4902_1_827 B K) (ec73929_4902_1_955 B K)) (ec73929_4902_1_894 B K ec73929_4902_1_341 (ec73929_4902_1_47 K) (ec73929_4902_1_849 B K) (ec73929_4902_1_945 B K)) (ec73929_4902_1_256 B K H g))) (ec73929_4902_1_995 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1071 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_714 ec73929_4902_1_773) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1035 B K (ec73929_4902_1_919 B K ec73929_4902_1_767 Bool.false (nat_lit 6399) (ec73929_4902_1_920 B K ec73929_4902_1_113 ec73929_4902_1_61 ec73929_4902_1_630 ec73929_4902_1_580 (ec73929_4902_1_916 B K ec73929_4902_1_72 ec73929_4902_1_613 (nat_lit 10) (ec73929_4902_1_911 B K ec73929_4902_1_403 ec73929_4902_1_72 (ec73929_4902_1_888 B K) (ec73929_4902_1_910 B K))) (ec73929_4902_1_908 B K ec73929_4902_1_383 ec73929_4902_1_61 (ec73929_4902_1_884 B K) (ec73929_4902_1_936 B K)) ec73929_4902_1_144))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1072 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 3)) ec73929_4902_1_766) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_896 B K ec73929_4902_1_766 Bool.true (nat_lit 3) (ec73929_4902_1_1069 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1075 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec73929_4902_1_158 (ec73929_4902_1_98 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_183 (ec73929_4902_1_639 B) ec73929_4902_1_596 ec73929_4902_1_158 (ec73929_4902_1_98 B) ec73929_4902_1_203 ec73929_4902_1_283 (ec73929_4902_1_671 B ec73929_4902_1_107 ec73929_4902_1_178 (nat_lit 5865) (ec73929_4902_1_668 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec73929_4902_1_876 B))) (ec73929_4902_1_674 B (ec73929_4902_1_9 B) ec73929_4902_1_229 (nat_lit 256) (ec73929_4902_1_665 B ec73929_4902_1_25 (ec73929_4902_1_9 B) ec73929_4902_1_233 (ec73929_4902_1_834 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec73929_4902_1_1068 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1076 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_802 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_774 ec73929_4902_1_802) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_901 B K ec73929_4902_1_774 ec73929_4902_1_802 Bool.true Bool.true (ec73929_4902_1_1072 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1078 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT ec73929_4902_1_139 ec73929_4902_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_459 ec73929_4902_1_471) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_990 B K (ec73929_4902_1_923 B K (nat_lit 100) (ec73929_4902_1_986 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1079 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_459 ec73929_4902_1_471) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_1078 B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1080 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) (Nat.add ec73929_4902_1_225 ec73929_4902_1_274) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_589 B) ec73929_4902_1_158 (ec73929_4902_1_98 B) ec73929_4902_1_225 ec73929_4902_1_274 (ec73929_4902_1_594 B ec73929_4902_1_107 ec73929_4902_1_175 (nat_lit 5865) (ec73929_4902_1_581 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74476)) (ec73929_4902_1_840 B))) (ec73929_4902_1_598 B (ec73929_4902_1_9 B) ec73929_4902_1_213 (nat_lit 256) (ec73929_4902_1_577 B ec73929_4902_1_35 (ec73929_4902_1_9 B) ec73929_4902_1_221 (ec73929_4902_1_807 B))) (ec73929_4902_1_1075 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1081 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) (Nat.mul (Nat.succ (nat_lit 2)) ec73929_4902_1_381) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_593 B ec73929_4902_1_381 Bool.true (nat_lit 2) (ec73929_4902_1_1080 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1082 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec73929_4902_1_96 B) (ec73929_4902_1_200 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_455 ec73929_4902_1_646) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_902 B K (ec73929_4902_1_96 B) (ec73929_4902_1_200 B) ec73929_4902_1_455 ec73929_4902_1_646 (ec73929_4902_1_898 B K (ec73929_4902_1_9 B) ec73929_4902_1_438 (nat_lit 65536) (ec73929_4902_1_890 B K ec73929_4902_1_95 (ec73929_4902_1_9 B) (ec73929_4902_1_536 B K) (ec73929_4902_1_973 B K))) (ec73929_4902_1_1023 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1083 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) ec73929_4902_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) (Nat.add ec73929_4902_1_413 ec73929_4902_1_430) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_589 B) ec73929_4902_1_413 ec73929_4902_1_430 Bool.true Bool.false (ec73929_4902_1_1081 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1085 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 2060)) ec73929_4902_1_654) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_919 B K ec73929_4902_1_654 Bool.true (nat_lit 2060) (ec73929_4902_1_1079 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1087 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_589 B) (Nat.add ec73929_4902_1_413 ec73929_4902_1_430) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1083 B K H g (ec73929_4902_1_593 B ec73929_4902_1_405 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4902_1_589 B) (ec73929_4902_1_94 B) (ec73929_4902_1_345 B) ec73929_4902_1_266 ec73929_4902_1_269 (ec73929_4902_1_594 B (ec73929_4902_1_9 B) ec73929_4902_1_230 (nat_lit 3) (ec73929_4902_1_581 B ec73929_4902_1_35 (ec73929_4902_1_9 B) ec73929_4902_1_221 (ec73929_4902_1_807 B))) (ec73929_4902_1_577 B ec73929_4902_1_100 (ec73929_4902_1_345 B) (ec73929_4902_1_343 B) (ec73929_4902_1_575 B)) (ec73929_4902_1_253 B)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1088 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_433 B K) (ec73929_4902_1_71 K (ec73929_4902_1_362 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_527 ec73929_4902_1_702) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_913 B K (ec73929_4902_1_433 B K) (ec73929_4902_1_71 K (ec73929_4902_1_362 B)) ec73929_4902_1_527 ec73929_4902_1_702 (ec73929_4902_1_911 B K ec73929_4902_1_263 (ec73929_4902_1_433 B K) (ec73929_4902_1_752 B K) (ec73929_4902_1_971 B K)) (ec73929_4902_1_1047 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1090 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec73929_4902_1_145 (ec73929_4902_1_358 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 74476) ec73929_4902_1_123 (ec73929_4902_1_544 B) (Nat.add ec73929_4902_1_413 ec73929_4902_1_430) ec73929_4902_1_145 (ec73929_4902_1_358 B) (Nat.mul (nat_lit 17595) ec73929_4902_1_191) (Nat.mul (nat_lit 256) ec73929_4902_1_259) (ec73929_4902_1_598 B ec73929_4902_1_107 ec73929_4902_1_191 (nat_lit 17595) (ec73929_4902_1_577 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74476)) (ec73929_4902_1_840 B))) (ec73929_4902_1_594 B (ec73929_4902_1_345 B) ec73929_4902_1_259 (nat_lit 256) (ec73929_4902_1_581 B ec73929_4902_1_100 (ec73929_4902_1_345 B) (ec73929_4902_1_343 B) (ec73929_4902_1_575 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec73929_4902_1_1087 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1091 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_455 ec73929_4902_1_646) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1082 B K (ec73929_4902_1_940 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1092 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_739 ec73929_4902_1_753) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1022 B K (ec73929_4902_1_919 B K ec73929_4902_1_751 Bool.false (nat_lit 6399) (ec73929_4902_1_920 B K ec73929_4902_1_63 ec73929_4902_1_493 ec73929_4902_1_560 ec73929_4902_1_555 (ec73929_4902_1_911 B K ec73929_4902_1_354 ec73929_4902_1_63 (ec73929_4902_1_874 B K) (ec73929_4902_1_954 B K)) (ec73929_4902_1_908 B K ec73929_4902_1_338 ec73929_4902_1_493 (ec73929_4902_1_841 B K) (ec73929_4902_1_958 B K)) ec73929_4902_1_657))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1093 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 3)) ec73929_4902_1_750) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_896 B K ec73929_4902_1_750 Bool.true (nat_lit 3) (ec73929_4902_1_1091 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1094 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_768 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_754 ec73929_4902_1_768) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_901 B K ec73929_4902_1_754 ec73929_4902_1_768 Bool.true Bool.true (ec73929_4902_1_1093 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1095 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add ec73929_4902_1_287 ec73929_4902_1_335) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_730 B ec73929_4902_1_145 (ec73929_4902_1_358 B) ec73929_4902_1_287 ec73929_4902_1_335 (ec73929_4902_1_726 B ec73929_4902_1_107 ec73929_4902_1_235 (nat_lit 17595) (ec73929_4902_1_720 B (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1379640)) (ec73929_4902_1_925 B))) (ec73929_4902_1_725 B (ec73929_4902_1_345 B) ec73929_4902_1_327 (nat_lit 256) (ec73929_4902_1_721 B ec73929_4902_1_125 (ec73929_4902_1_345 B) ec73929_4902_1_563 (ec73929_4902_1_719 B))) (ec73929_4902_1_1090 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1096 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.mul (Nat.succ (nat_lit 9)) ec73929_4902_1_453) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_731 B ec73929_4902_1_453 Bool.true (nat_lit 9) (ec73929_4902_1_1095 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1097 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_527 ec73929_4902_1_702) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1088 B K ((ec73929_4902_1_372 B K).2.2.2.2.2.2.2.2.2.2.1 ((ec73929_4902_1_372 B K).1 (ec73929_4902_1_254 B K H g) ((ec73929_4902_1_348 B).2.1 (ec73929_4902_1_941 B K H g))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1098 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) ec73929_4902_1_314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add ec73929_4902_1_482 ec73929_4902_1_314) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_728 B ec73929_4902_1_482 ec73929_4902_1_314 Bool.true Bool.true (ec73929_4902_1_1096 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1099 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 3199)) ec73929_4902_1_785) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_919 B K ec73929_4902_1_785 Bool.false (nat_lit 3199) (ec73929_4902_1_1097 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1100 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add ec73929_4902_1_482 ec73929_4902_1_314) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1098 B K H g (ec73929_4902_1_731 B ec73929_4902_1_275 Bool.true (nat_lit 61261) (ec73929_4902_1_730 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 (nat_lit 0) ec73929_4902_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4902_1_722 B)) (ec73929_4902_1_928 B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1101 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_778 ec73929_4902_1_699) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1053 B K (ec73929_4902_1_896 B K ec73929_4902_1_691 Bool.false (nat_lit 262143) (ec73929_4902_1_895 B K (ec73929_4902_1_66 B) (ec73929_4902_1_115 B) ec73929_4902_1_444 ec73929_4902_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_4902_1_891 B K) (ec73929_4902_1_9 B) ec73929_4902_1_444 (ec73929_4902_1_894 B K ec73929_4902_1_95 (ec73929_4902_1_9 B) (ec73929_4902_1_536 B K) (ec73929_4902_1_973 B K))) (ec73929_4902_1_894 B K ec73929_4902_1_356 (ec73929_4902_1_115 B) (ec73929_4902_1_872 B K) (ec73929_4902_1_934 B K)) (ec73929_4902_1_56 B)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1102 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4902_1_290 B K) (ec73929_4902_1_201 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_685 ec73929_4902_1_469) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_1065 B K (ec73929_4902_1_908 B K ec73929_4902_1_83 (ec73929_4902_1_290 B K) ec73929_4902_1_485 (ec73929_4902_1_982 B K))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1104 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (ec73929_4902_1_290 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_433 B K) ec73929_4902_1_365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_476 ec73929_4902_1_689) Bool.false :=
  fun (B K : Real) ↦ ec73929_4902_1_918 B K (ec73929_4902_1_290 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_433 B K) ec73929_4902_1_365) ec73929_4902_1_476 ec73929_4902_1_689 (ec73929_4902_1_911 B K ec73929_4902_1_83 (ec73929_4902_1_290 B K) ec73929_4902_1_485 (ec73929_4902_1_982 B K)) (ec73929_4902_1_1064 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1105 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_685 ec73929_4902_1_469) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1102 B K (ec73929_4902_1_943 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1106 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_742 ec73929_4902_1_737) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1025 B K (ec73929_4902_1_1044 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1107 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.mul (Nat.succ (nat_lit 3199)) ec73929_4902_1_761) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_919 B K ec73929_4902_1_761 Bool.false (nat_lit 3199) (ec73929_4902_1_1105 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1109 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_769 ec73929_4902_1_787) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_915 B K ec73929_4902_1_769 ec73929_4902_1_787 Bool.false Bool.false (ec73929_4902_1_1107 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1111 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_846 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_826 ec73929_4902_1_846) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_915 B K ec73929_4902_1_826 ec73929_4902_1_846 Bool.false Bool.false (ec73929_4902_1_1106 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1114 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_704 ec73929_4902_1_734) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1067 B K (ec73929_4902_1_1034 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1116 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_816 ec73929_4902_1_835) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1010 B K (ec73929_4902_1_1071 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1117 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_829 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_819 ec73929_4902_1_829) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_819 ec73929_4902_1_829 Bool.false Bool.false (ec73929_4902_1_1114 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1121 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_480 ec73929_4902_1_663) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec73929_4902_1_1001 B K (ec73929_4902_1_1085 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1123 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) ec73929_4902_1_922 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_889 ec73929_4902_1_922) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K ec73929_4902_1_889 ec73929_4902_1_922 Bool.false Bool.false (ec73929_4902_1_1116 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1124 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_780 ec73929_4902_1_843) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1051 B K (ec73929_4902_1_1070 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1125 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_869 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_886 ec73929_4902_1_869) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_901 B K ec73929_4902_1_886 ec73929_4902_1_869 Bool.false Bool.true (ec73929_4902_1_1124 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1127 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_693 ec73929_4902_1_830) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_994 B K (ec73929_4902_1_1101 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1133 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_769 ec73929_4902_1_787) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1109 B K H g (ec73929_4902_1_1099 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1134 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_819 ec73929_4902_1_829) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_1117 B K (ec73929_4902_1_1092 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1142 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_826 ec73929_4902_1_846) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1111 B K H g (ec73929_4902_1_1133 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1148 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add ec73929_4902_1_889 ec73929_4902_1_922) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1123 B K (ec73929_4902_1_1142 B K H g)

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


