-- Prove2me | Definitions.hex_ab.hex_46.Def_OAIQ844VE251
-- name    : OAIQ844VE251
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:13:26.134363+00:00
-- url     : https://prove2.me/theorems/ab46308e-8a15-57e1-b00b-610d6fa4c416
-- title:
--   Definitions bundle OAIQ844VE251 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 96 declarations of OpenAI's Lean: 37 definitions and 59 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_3`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_38`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_42`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_43`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_57`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_6`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_9`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_540`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_543`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_544`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_545`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_546`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_548`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_558`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_559`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_560`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_561`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_562`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_564`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_568`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_570`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_572`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_573`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_574`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_575`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_576`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_577`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE235`, `OAIQ844VE236` and `OAIQ844VE237` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE266`, `OAIQ844VE267` and `OAIQ844VE268`.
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
import Definitions.hex_a4.hex_6c.Def_OAIQ844VE235
import Definitions.hex_17.hex_d4.Def_OAIQ844VE236
import Definitions.hex_c2.hex_0b.Def_OAIQ844VE237

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec73929_4268_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_28

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_28

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_43

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_538 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Y : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ ec73929_5836_1_444 B K H a p ec_h0 x₀ Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_539 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (Y : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (r : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ ec73929_5836_1_514 B K H a p ec_h0 r (ec73929_5836_1_529 B K H a p ec_h0 Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_540 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (Y : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (r : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ ec73929_5836_1_518 B K H a p ec_h0 r (ec73929_5836_1_529 B K H a p ec_h0 Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_541 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Y : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (r : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ ec73929_5836_1_493 p ec_h0 (ec73929_5836_1_527 B K H a p ec_h0 x₀ r) (ec73929_5836_1_538 B K H a p ec_h0 x₀ Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_542 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_497 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_543 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_497 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_544 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_500 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_545 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_543 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_546 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_544 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_547 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_545 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_548 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_546 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_557 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_498 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_558 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_497 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_559 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_5836_1_496 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_560 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_241 B K H a p) (ec73929_5836_1_93 p) (ec73929_5836_1_270 B K H a p) (ec73929_5836_1_98 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_504 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_561 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_5836_1_66 B K H a))) Nat ec73929_5836_1_6) (ec73929_5836_1_93 p)) (ec73929_5836_1_67 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_5836_1_66 B K H a))) Nat ec73929_5836_1_6) (ec73929_5836_1_93 p) (ec73929_5836_1_143 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_501 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_562 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_5836_1_66 B K H a))) Nat ec73929_5836_1_6) (ec73929_5836_1_93 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_503 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_564 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_500 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_565 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_67 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_67 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_67 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_5836_1_505 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_568 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_5836_1_66 B K H a))) Nat ec73929_5836_1_6) (ec73929_5836_1_122 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_516 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_570 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_515 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_571 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_523 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_572 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_518 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_573 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_5836_1_66 B K H a))) Nat ec73929_5836_1_6) (ec73929_5836_1_122 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_524 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_574 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_506 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_575 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_509 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_576 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_513 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_577 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → SubNegMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_522 B K H a p ec_h0

/-! ## Correcting -/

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
theorem ec27162_7006_1_1538 :
    ∀ (H B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_132 d) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K)

omit g in
theorem ec27162_7006_1_1546 :
    ∀ (H B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_132 d) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K)

omit g in
theorem ec27162_7006_1_1552 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1541 H B K) (Nat.add k l) Bool.true :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1541 H B K)

omit g in
theorem ec27162_7006_1_1575 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1522 A D κ H c B K S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_102 H) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1522 A D κ H c B K S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_102 H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1522 A D κ H c B K S) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1522 A D κ H c B K S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_102 H) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_102 H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H)))))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (ec27162_7006_1_1560 A D κ H c B K S).2.2.2.2.2.2

omit g in
theorem ec27162_7006_1_1577 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {b c_1 : Prop}, @Eq.{1} Prop (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) b → @Eq.{1} Prop b c_1 → @Eq.{1} Prop (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) c_1 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Eq.trans.{1} Prop (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165)

omit g in
theorem ec27162_7006_1_1579 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14484252672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14484252672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_238 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)

omit g in
theorem ec27162_7006_1_1584 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14484252672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14484252672) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)

omit g in
theorem ec27162_7006_1_1585 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)

omit g in
theorem ec27162_7006_1_1587 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14484252672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14484252672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_238 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)

omit g in
theorem ec27162_7006_1_1588 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1586 B K)

omit g in
theorem ec27162_7006_1_1590 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_8 ec27162_7006_1_415 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_189 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_8 (ec27162_7006_1_662 A D κ H c S) ec27162_7006_1_415 (ec27162_7006_1_1004 A D κ H c S)

omit g in
theorem ec27162_7006_1_1591 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1586 B K)

omit g in
theorem ec27162_7006_1_1592 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1586 B K)

omit g in
theorem ec27162_7006_1_1594 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1586 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1586 B K)

omit g in
theorem ec27162_7006_1_1595 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (ec27162_7006_1_1575 A D κ H c B K S).2.2.2.2.1

omit g in
theorem ec27162_7006_1_1597 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT B (ec27162_7006_1_1582 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_7006_1_1582 A D κ H c B K S) B

omit g in
theorem ec27162_7006_1_1602 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT B (ec27162_7006_1_1593 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false B (ec27162_7006_1_1593 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1611 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_215 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)

omit g in
theorem ec27162_7006_1_1612 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)

omit g in
theorem ec27162_7006_1_1613 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)

omit g in
theorem ec27162_7006_1_1615 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_215 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)

omit g in
theorem ec27162_7006_1_1616 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1610 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1610 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1610 B K)

omit g in
theorem ec27162_7006_1_1617 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1610 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1610 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1610 B K)

omit g in
theorem ec27162_7006_1_1621 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {b c_1 : Prop}, @Eq.{1} Prop (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_600) b → @Eq.{1} Prop b c_1 → @Eq.{1} Prop (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_600) c_1 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Eq.trans.{1} Prop (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_600)

omit g in
theorem ec27162_7006_1_1643 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)

omit g in
theorem ec27162_7006_1_1644 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_117 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1648 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1649 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1651 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_252 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)

omit g in
theorem ec27162_7006_1_1652 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)

omit g in
theorem ec27162_7006_1_1653 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1655 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_117 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1658 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1659 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_252 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)

omit g in
theorem ec27162_7006_1_1660 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1647 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1647 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1647 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1647 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1662 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) ec27162_7006_1_157 ec27162_7006_1_462 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1586 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_157) (Nat.mul n ec27162_7006_1_462) :=
  fun (B K : Real) ↦ ec27162_7006_1_1591 B K ec27162_7006_1_157 ec27162_7006_1_462

omit g in
theorem ec27162_7006_1_1663 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1647 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1647 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1647 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1647 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1704 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_211 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_322 (ec27162_7006_1_1686 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1705 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_333 (ec27162_7006_1_1686 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1707 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_339 (ec27162_7006_1_1686 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1708 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_211 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_299 (ec27162_7006_1_1686 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1711 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1709 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1712 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1709 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1713 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1709 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1709 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1724 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_8 (ec27162_7006_1_755 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_189 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_8 (ec27162_7006_1_746 A D κ H c S) (ec27162_7006_1_755 A D κ H c S) (ec27162_7006_1_1195 A D κ H c S)

omit g in
theorem ec27162_7006_1_1730 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) ec27162_7006_1_117 (ec27162_7006_1_917 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1252 A D κ H c S ec27162_7006_1_117 ec27162_7006_1_271 (ec27162_7006_1_917 A D κ H c S) (ec27162_7006_1_1242 A D κ H c S)

omit g in
theorem ec27162_7006_1_1814 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) ec27162_7006_1_146 (ec27162_7006_1_704 B) :=
  fun (B : Real) ↦ ec27162_7006_1_1390 B ec27162_7006_1_146 ec27162_7006_1_980 (ec27162_7006_1_704 B) (ec27162_7006_1_1388 B)

omit g in
theorem ec27162_7006_1_1817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 ec27162_7006_1_146 ec27162_7006_1_1193 :=
  ec27162_7006_1_1410 ec27162_7006_1_146 ec27162_7006_1_103 ec27162_7006_1_1193 ec27162_7006_1_1404

omit g in
theorem ec27162_7006_1_1894 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) ec27162_7006_1_15 ec27162_7006_1_419 :=
  fun (B : Real) ↦ ec27162_7006_1_1390 B ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1814 B)

omit g in
theorem ec27162_7006_1_1909 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) ec27162_7006_1_116 (ec27162_7006_1_1194 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1584 B K ec27162_7006_1_116 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1194 B K) (ec27162_7006_1_1585 B K)

omit g in
theorem ec27162_7006_1_1922 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 ec27162_7006_1_15 ec27162_7006_1_419 :=
  ec27162_7006_1_1410 ec27162_7006_1_15 ec27162_7006_1_980 ec27162_7006_1_419 ec27162_7006_1_1817

omit g in
theorem ec27162_7006_1_1923 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) ec27162_7006_1_149 (ec27162_7006_1_1192 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1613 B K ec27162_7006_1_149 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1192 B K) (ec27162_7006_1_1612 B K)

omit g in
theorem ec27162_7006_1_1931 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) ec27162_7006_1_109 (ec27162_7006_1_1325 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1643 B K ec27162_7006_1_109 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1325 B K) (ec27162_7006_1_1652 B K)

omit g in
theorem ec27162_7006_1_1956 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K) ec27162_7006_1_28 (ec27162_7006_1_1059 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1584 B K ec27162_7006_1_28 ec27162_7006_1_157 (ec27162_7006_1_1059 B K) (ec27162_7006_1_1909 B K)

omit g in
theorem ec27162_7006_1_1962 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K) ec27162_7006_1_18 ec27162_7006_1_489 :=
  fun (B K : Real) ↦ ec27162_7006_1_1613 B K ec27162_7006_1_18 (ec27162_7006_1_979 B K) ec27162_7006_1_489 (ec27162_7006_1_1923 B K)

omit g in
theorem ec27162_7006_1_1985 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K) ec27162_7006_1_43 ec27162_7006_1_411 :=
  fun (B K : Real) ↦ ec27162_7006_1_1643 B K ec27162_7006_1_43 (ec27162_7006_1_1093 B K) ec27162_7006_1_411 (ec27162_7006_1_1931 B K)

omit g in
theorem ec27162_7006_1_2978 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1541 H B K) (Nat.add k l) Bool.true :=
  fun (H B K : Real) ↦ ec27162_7006_1_1552 H B K

omit g in
theorem ec27162_7006_1_3111 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1541 H B K) (Nat.add k l) Bool.true :=
  fun (H B K : Real) ↦ ec27162_7006_1_2978 H B K

omit g in
theorem ec27162_7006_1_3186 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1541 H B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1541 H B K) (Nat.add k l) Bool.true :=
  fun (H B K : Real) ↦ ec27162_7006_1_3111 H B K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


