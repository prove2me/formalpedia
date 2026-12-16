-- Prove2me | Definitions.hex_c5.hex_59.Def_OAIQ844VE157
-- name    : OAIQ844VE157
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:47:57.245566+00:00
-- url     : https://prove2.me/theorems/c559beb8-262a-5b3f-b9f7-a2c3f1d77431
-- title:
--   Definitions bundle OAIQ844VE157 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 260 declarations of OpenAI's Lean: 254 definitions and 6 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_79`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_81`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_93`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1045`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_11`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_142` and 214 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE130`, `OAIQ844VE135`, `OAIQ844VE136` and `OAIQ844VE137` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE177`, `OAIQ844VE178` and `OAIQ844VE179`.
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
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE135
import Definitions.hex_b4.hex_89.Def_OAIQ844VE136
import Definitions.hex_1a.hex_7f.Def_OAIQ844VE137

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

lemma eval_input (x : a.Axis → ℤ) (i) :
    eval (center p a.s x) (a.input p i) = center p a.s (a.decode x) i := by
  unfold center input decode
  simpa only [Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p a.s (ZMod p))) x (a.code i)).symm

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_79 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_3569_1_7 (ec73929_3569_1_46 B K H a p)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_81 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_59 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_93 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → CommRing.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_3569_1_23 B K H a) (ZMod p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_3569_1_47 B K H a p (ZMod p) ec_h0 (ZMod.commRing p)

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

def pack (θ : ℤ) (x : S.σ → ℤ) (U : M S → ℤ) (V W : M S → M S → ℤ) :
    Vars' S → ℤ :=
  fun k =>
    k.elim θ (Sum.elim x (Sum.elim U (Sum.elim (Function.uncurry V) (Function.uncurry W))))

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_3608_1_335 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_3608_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_7) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_7 ec27162_3608_1_79 ec27162_3608_1_63 (ec27162_3608_1_329 A B)

omit g in
theorem ec27162_3608_1_341 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_3608_1_79)) (Nat.mul (nat_lit 100) ec27162_3608_1_107) :=
  fun (A B : Real) ↦ ec27162_3608_1_260 A B ec27162_3608_1_79 ec27162_3608_1_107 (nat_lit 100) (ec27162_3608_1_335 A B)

omit g in
theorem ec27162_3608_1_346 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_3608_1_28) ec27162_3608_1_106 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_3608_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_3608_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_112 ec27162_3608_1_106) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_264 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_3608_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_3608_1_28) ec27162_3608_1_112 ec27162_3608_1_106 (ec27162_3608_1_341 A B)

end Setup

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007316) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118836) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_7006_1_62

omit g in
@[reducible] noncomputable def ec27162_7006_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_51

omit g in
@[reducible] noncomputable def ec27162_7006_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_7006_1_53

omit g in
@[reducible] noncomputable def ec27162_7006_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_7006_1_43

omit g in
@[reducible] noncomputable def ec27162_7006_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec27162_7006_1_10

omit g in
@[reducible] noncomputable def ec27162_7006_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_7006_1_42

omit g in
@[reducible] noncomputable def ec27162_7006_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec27162_7006_1_52

omit g in
@[reducible] noncomputable def ec27162_7006_1_114 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec27162_7006_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec27162_7006_1_8

omit g in
@[reducible] noncomputable def ec27162_7006_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) ec27162_7006_1_28

omit g in
@[reducible] noncomputable def ec27162_7006_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_7006_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec27162_7006_1_53

omit g in
@[reducible] noncomputable def ec27162_7006_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_68

omit g in
@[reducible] noncomputable def ec27162_7006_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) ec27162_7006_1_11

omit g in
@[reducible] noncomputable def ec27162_7006_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_22

omit g in
@[reducible] noncomputable def ec27162_7006_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) ec27162_7006_1_35

omit g in
@[reducible] noncomputable def ec27162_7006_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_19

omit g in
@[reducible] noncomputable def ec27162_7006_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007316) ec27162_7006_1_13

omit g in
@[reducible] noncomputable def ec27162_7006_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_7006_1_61

omit g in
@[reducible] noncomputable def ec27162_7006_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_7006_1_50

omit g in
@[reducible] noncomputable def ec27162_7006_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_21

omit g in
@[reducible] noncomputable def ec27162_7006_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_7006_1_44

omit g in
@[reducible] noncomputable def ec27162_7006_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec27162_7006_1_8

omit g in
@[reducible] noncomputable def ec27162_7006_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118836) ec27162_7006_1_33

omit g in
@[reducible] noncomputable def ec27162_7006_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) ec27162_7006_1_34

omit g in
@[reducible] noncomputable def ec27162_7006_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_20

omit g in
@[reducible] noncomputable def ec27162_7006_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_7006_1_71

omit g in
@[reducible] noncomputable def ec27162_7006_1_139 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_7006_1_15

omit g in
@[reducible] noncomputable def ec27162_7006_1_140 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec27162_7006_1_22

omit g in
@[reducible] noncomputable def ec27162_7006_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_46

omit g in
@[reducible] noncomputable def ec27162_7006_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_7006_1_37

omit g in
@[reducible] noncomputable def ec27162_7006_1_143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_4

omit g in
@[reducible] noncomputable def ec27162_7006_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_15

omit g in
@[reducible] noncomputable def ec27162_7006_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_7006_1_26

omit g in
@[reducible] noncomputable def ec27162_7006_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) ec27162_7006_1_18

omit g in
@[reducible] noncomputable def ec27162_7006_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_55

omit g in
@[reducible] noncomputable def ec27162_7006_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_125

omit g in
@[reducible] noncomputable def ec27162_7006_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131

omit g in
@[reducible] noncomputable def ec27162_7006_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_122

omit g in
@[reducible] noncomputable def ec27162_7006_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_138

omit g in
@[reducible] noncomputable def ec27162_7006_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_122

omit g in
@[reducible] noncomputable def ec27162_7006_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_108

omit g in
@[reducible] noncomputable def ec27162_7006_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_142

omit g in
@[reducible] noncomputable def ec27162_7006_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_142

omit g in
@[reducible] noncomputable def ec27162_7006_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_125

omit g in
@[reducible] noncomputable def ec27162_7006_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_138

omit g in
@[reducible] noncomputable def ec27162_7006_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131

omit g in
@[reducible] noncomputable def ec27162_7006_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_108

omit g in
@[reducible] noncomputable def ec27162_7006_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_7006_1_147

omit g in
@[reducible] noncomputable def ec27162_7006_1_187 :
    Nat :=
  ec27162_7006_1_153 (nat_lit 1)

omit g in
theorem ec27162_7006_1_189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec27162_7006_1_131

omit g in
@[reducible] noncomputable def ec27162_7006_1_192 :
    Nat :=
  ec27162_7006_1_168 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_7006_1_105

omit g in
@[reducible] noncomputable def ec27162_7006_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_121

omit g in
@[reducible] noncomputable def ec27162_7006_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_7006_1_128

omit g in
@[reducible] noncomputable def ec27162_7006_1_199 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_145

omit g in
@[reducible] noncomputable def ec27162_7006_1_202 :
    Nat :=
  ec27162_7006_1_172 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_203 :
    Nat :=
  ec27162_7006_1_155 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) ec27162_7006_1_133

omit g in
@[reducible] noncomputable def ec27162_7006_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) ec27162_7006_1_120

omit g in
@[reducible] noncomputable def ec27162_7006_1_208 :
    Nat :=
  ec27162_7006_1_178 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_7006_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_146) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_7006_1_146

omit g in
@[reducible] noncomputable def ec27162_7006_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_146

omit g in
@[reducible] noncomputable def ec27162_7006_1_212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) ec27162_7006_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_121) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec27162_7006_1_121

omit g in
@[reducible] noncomputable def ec27162_7006_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) ec27162_7006_1_149

omit g in
@[reducible] noncomputable def ec27162_7006_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_119

omit g in
@[reducible] noncomputable def ec27162_7006_1_217 :
    Nat :=
  ec27162_7006_1_163 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_219 :
    Nat :=
  ec27162_7006_1_183 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_129

omit g in
@[reducible] noncomputable def ec27162_7006_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec27162_7006_1_110

omit g in
@[reducible] noncomputable def ec27162_7006_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec27162_7006_1_113

omit g in
@[reducible] noncomputable def ec27162_7006_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_150

omit g in
@[reducible] noncomputable def ec27162_7006_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_141

omit g in
@[reducible] noncomputable def ec27162_7006_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_7006_1_127

omit g in
@[reducible] noncomputable def ec27162_7006_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_134

omit g in
@[reducible] noncomputable def ec27162_7006_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) ec27162_7006_1_116

omit g in
@[reducible] noncomputable def ec27162_7006_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_124

omit g in
@[reducible] noncomputable def ec27162_7006_1_240 :
    Nat :=
  ec27162_7006_1_152 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_242 :
    Nat :=
  ec27162_7006_1_184 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_243 :
    Nat :=
  ec27162_7006_1_156 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_245 :
    Nat :=
  ec27162_7006_1_158 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_7006_1_112

omit g in
@[reducible] noncomputable def ec27162_7006_1_247 :
    Nat :=
  ec27162_7006_1_179 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_7006_1_130

omit g in
@[reducible] noncomputable def ec27162_7006_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_7006_1_109

omit g in
@[reducible] noncomputable def ec27162_7006_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_107

omit g in
@[reducible] noncomputable def ec27162_7006_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_252

omit g in
@[reducible] noncomputable def ec27162_7006_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_193

omit g in
@[reducible] noncomputable def ec27162_7006_1_259 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_186

omit g in
@[reducible] noncomputable def ec27162_7006_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_226

omit g in
@[reducible] noncomputable def ec27162_7006_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_197

omit g in
@[reducible] noncomputable def ec27162_7006_1_266 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_246

omit g in
@[reducible] noncomputable def ec27162_7006_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_238

omit g in
@[reducible] noncomputable def ec27162_7006_1_276 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_238

omit g in
@[reducible] noncomputable def ec27162_7006_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_193

omit g in
@[reducible] noncomputable def ec27162_7006_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_186

omit g in
@[reducible] noncomputable def ec27162_7006_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_226

omit g in
@[reducible] noncomputable def ec27162_7006_1_282 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_236

omit g in
@[reducible] noncomputable def ec27162_7006_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_236

omit g in
@[reducible] noncomputable def ec27162_7006_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_288 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_211

omit g in
@[reducible] noncomputable def ec27162_7006_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_211

omit g in
@[reducible] noncomputable def ec27162_7006_1_291 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_197

omit g in
@[reducible] noncomputable def ec27162_7006_1_293 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_246

omit g in
@[reducible] noncomputable def ec27162_7006_1_298 :
    Nat :=
  ec27162_7006_1_183 ec27162_7006_1_8

omit g in
@[reducible] noncomputable def ec27162_7006_1_301 :
    Nat :=
  ec27162_7006_1_285 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_232

omit g in
@[reducible] noncomputable def ec27162_7006_1_304 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_7006_1_247

omit g in
@[reducible] noncomputable def ec27162_7006_1_306 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_217

omit g in
@[reducible] noncomputable def ec27162_7006_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_253

omit g in
@[reducible] noncomputable def ec27162_7006_1_310 :
    Nat :=
  ec27162_7006_1_284 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_311 :
    Nat :=
  ec27162_7006_1_172 ec27162_7006_1_37

omit g in
@[reducible] noncomputable def ec27162_7006_1_324 :
    Nat :=
  ec27162_7006_1_163 ec27162_7006_1_53

omit g in
@[reducible] noncomputable def ec27162_7006_1_328 :
    Nat :=
  ec27162_7006_1_276 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_337 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_7006_1_192

omit g in
@[reducible] noncomputable def ec27162_7006_1_340 :
    Nat :=
  ec27162_7006_1_291 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_345 :
    Nat :=
  ec27162_7006_1_282 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_346 :
    Nat :=
  ec27162_7006_1_263 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_202

omit g in
@[reducible] noncomputable def ec27162_7006_1_349 :
    Nat :=
  ec27162_7006_1_261 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_352 :
    Nat :=
  ec27162_7006_1_292 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_354 :
    Nat :=
  ec27162_7006_1_179 ec27162_7006_1_71

omit g in
@[reducible] noncomputable def ec27162_7006_1_356 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_217

omit g in
@[reducible] noncomputable def ec27162_7006_1_357 :
    Nat :=
  ec27162_7006_1_259 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_359 :
    Nat :=
  ec27162_7006_1_289 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_360 :
    Nat :=
  ec27162_7006_1_156 ec27162_7006_1_71

omit g in
@[reducible] noncomputable def ec27162_7006_1_363 :
    Nat :=
  ec27162_7006_1_257 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_366 :
    Nat :=
  ec27162_7006_1_279 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_367 :
    Nat :=
  ec27162_7006_1_293 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_368 :
    Nat :=
  ec27162_7006_1_184 ec27162_7006_1_53

omit g in
@[reducible] noncomputable def ec27162_7006_1_370 :
    Nat :=
  ec27162_7006_1_280 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_375 :
    Nat :=
  ec27162_7006_1_266 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_378 :
    Nat :=
  ec27162_7006_1_153 ec27162_7006_1_8

omit g in
@[reducible] noncomputable def ec27162_7006_1_380 :
    Nat :=
  ec27162_7006_1_281 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_391 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_378

omit g in
@[reducible] noncomputable def ec27162_7006_1_402 :
    Nat :=
  ec27162_7006_1_285 ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_408 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_324

omit g in
@[reducible] noncomputable def ec27162_7006_1_409 :
    Nat :=
  ec27162_7006_1_284 ec27162_7006_1_61

omit g in
@[reducible] noncomputable def ec27162_7006_1_413 :
    Nat :=
  ec27162_7006_1_266 ec27162_7006_1_42

omit g in
@[reducible] noncomputable def ec27162_7006_1_418 :
    Nat :=
  ec27162_7006_1_293 ec27162_7006_1_42

omit g in
@[reducible] noncomputable def ec27162_7006_1_423 :
    Nat :=
  ec27162_7006_1_257 ec27162_7006_1_62

omit g in
@[reducible] noncomputable def ec27162_7006_1_424 :
    Nat :=
  ec27162_7006_1_281 ec27162_7006_1_10

omit g in
@[reducible] noncomputable def ec27162_7006_1_426 :
    Nat :=
  ec27162_7006_1_280 ec27162_7006_1_26

omit g in
@[reducible] noncomputable def ec27162_7006_1_427 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_359

omit g in
@[reducible] noncomputable def ec27162_7006_1_431 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_324

omit g in
@[reducible] noncomputable def ec27162_7006_1_435 :
    Nat :=
  ec27162_7006_1_261 ec27162_7006_1_10

omit g in
@[reducible] noncomputable def ec27162_7006_1_440 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_301

omit g in
@[reducible] noncomputable def ec27162_7006_1_445 :
    Nat :=
  ec27162_7006_1_279 ec27162_7006_1_62

omit g in
@[reducible] noncomputable def ec27162_7006_1_446 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_7006_1_366

omit g in
@[reducible] noncomputable def ec27162_7006_1_462 :
    Nat :=
  ec27162_7006_1_276 ec27162_7006_1_28

omit g in
@[reducible] noncomputable def ec27162_7006_1_463 :
    Nat :=
  ec27162_7006_1_259 ec27162_7006_1_26

omit g in
@[reducible] noncomputable def ec27162_7006_1_465 :
    Nat :=
  ec27162_7006_1_291 ec27162_7006_1_27

omit g in
@[reducible] noncomputable def ec27162_7006_1_468 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_370

omit g in
@[reducible] noncomputable def ec27162_7006_1_473 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_7006_1_375

omit g in
@[reducible] noncomputable def ec27162_7006_1_478 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_360

omit g in
@[reducible] noncomputable def ec27162_7006_1_479 :
    Nat :=
  ec27162_7006_1_263 ec27162_7006_1_50

omit g in
@[reducible] noncomputable def ec27162_7006_1_485 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_352

omit g in
@[reducible] noncomputable def ec27162_7006_1_493 :
    Nat :=
  Nat.mul (nat_lit 5957) ec27162_7006_1_349

omit g in
@[reducible] noncomputable def ec27162_7006_1_495 :
    Nat :=
  ec27162_7006_1_288 ec27162_7006_1_15

omit g in
@[reducible] noncomputable def ec27162_7006_1_501 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_427

omit g in
@[reducible] noncomputable def ec27162_7006_1_510 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_465

omit g in
@[reducible] noncomputable def ec27162_7006_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec27162_7006_1_347

omit g in
@[reducible] noncomputable def ec27162_7006_1_529 :
    Nat :=
  ec27162_7006_1_285 ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_533 :
    Nat :=
  ec27162_7006_1_288 ec27162_7006_1_146

omit g in
@[reducible] noncomputable def ec27162_7006_1_534 :
    Nat :=
  ec27162_7006_1_281 ec27162_7006_1_110

omit g in
@[reducible] noncomputable def ec27162_7006_1_537 :
    Nat :=
  ec27162_7006_1_293 ec27162_7006_1_112

omit g in
@[reducible] noncomputable def ec27162_7006_1_540 :
    Nat :=
  ec27162_7006_1_266 ec27162_7006_1_112

omit g in
@[reducible] noncomputable def ec27162_7006_1_541 :
    Nat :=
  Nat.mul (nat_lit 2560) ec27162_7006_1_424

omit g in
@[reducible] noncomputable def ec27162_7006_1_543 :
    Nat :=
  ec27162_7006_1_289 ec27162_7006_1_146

omit g in
@[reducible] noncomputable def ec27162_7006_1_549 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_418

omit g in
@[reducible] noncomputable def ec27162_7006_1_550 :
    Nat :=
  ec27162_7006_1_279 ec27162_7006_1_105

omit g in
@[reducible] noncomputable def ec27162_7006_1_552 :
    Nat :=
  ec27162_7006_1_274 ec27162_7006_1_116

omit g in
@[reducible] noncomputable def ec27162_7006_1_562 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_423

omit g in
@[reducible] noncomputable def ec27162_7006_1_567 :
    Nat :=
  ec27162_7006_1_257 ec27162_7006_1_105

omit g in
@[reducible] noncomputable def ec27162_7006_1_571 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_7006_1_462

omit g in
@[reducible] noncomputable def ec27162_7006_1_573 :
    Nat :=
  ec27162_7006_1_291 ec27162_7006_1_117

omit g in
@[reducible] noncomputable def ec27162_7006_1_581 :
    Nat :=
  ec27162_7006_1_261 ec27162_7006_1_110

omit g in
@[reducible] noncomputable def ec27162_7006_1_588 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_402

omit g in
@[reducible] noncomputable def ec27162_7006_1_597 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_573

omit g in
@[reducible] noncomputable def ec27162_7006_1_601 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_537

omit g in
@[reducible] noncomputable def ec27162_7006_1_603 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_529

omit g in
@[reducible] noncomputable def ec27162_7006_1_621 :
    Nat :=
  ec27162_7006_1_597 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_623 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_533

omit g in
@[reducible] noncomputable def ec27162_7006_1_637 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_7006_1_552

omit g in
@[reducible] noncomputable def ec27162_7006_1_639 :
    Nat :=
  Nat.mul (nat_lit 595) ec27162_7006_1_540

omit g in
@[reducible] noncomputable def ec27162_7006_1_644 :
    Nat → Nat :=
  Nat.add ec27162_7006_1_621

omit g in
@[reducible] noncomputable def ec27162_7006_1_706 :
    Nat :=
  Nat.add ec27162_7006_1_368 ec27162_7006_1_356

omit g in
@[reducible] noncomputable def ec27162_7006_1_714 :
    Nat :=
  Nat.add ec27162_7006_1_242 ec27162_7006_1_408

omit g in
@[reducible] noncomputable def ec27162_7006_1_719 :
    Nat :=
  Nat.add ec27162_7006_1_337 ec27162_7006_1_311

omit g in
@[reducible] noncomputable def ec27162_7006_1_734 :
    Nat :=
  ec27162_7006_1_510 ec27162_7006_1_340

omit g in
@[reducible] noncomputable def ec27162_7006_1_743 :
    Nat :=
  ec27162_7006_1_510 ec27162_7006_1_301

omit g in
@[reducible] noncomputable def ec27162_7006_1_771 :
    Nat :=
  Nat.add ec27162_7006_1_328 ec27162_7006_1_571

omit g in
@[reducible] noncomputable def ec27162_7006_1_788 :
    Nat :=
  ec27162_7006_1_597 ec27162_7006_1_402

omit g in
@[reducible] noncomputable def ec27162_7006_1_799 :
    Nat :=
  Nat.add ec27162_7006_1_435 ec27162_7006_1_581

omit g in
@[reducible] noncomputable def ec27162_7006_1_801 :
    Nat :=
  Nat.add ec27162_7006_1_543 ec27162_7006_1_495

omit g in
@[reducible] noncomputable def ec27162_7006_1_808 :
    Nat :=
  Nat.add ec27162_7006_1_562 ec27162_7006_1_446

omit g in
@[reducible] noncomputable def ec27162_7006_1_810 :
    Nat :=
  Nat.add ec27162_7006_1_567 ec27162_7006_1_445

omit g in
@[reducible] noncomputable def ec27162_7006_1_811 :
    Nat :=
  Nat.add ec27162_7006_1_541 ec27162_7006_1_493

omit g in
@[reducible] noncomputable def ec27162_7006_1_812 :
    Nat :=
  ec27162_7006_1_510 ec27162_7006_1_573

omit g in
@[reducible] noncomputable def ec27162_7006_1_821 :
    Nat :=
  Nat.add ec27162_7006_1_601 ec27162_7006_1_473

omit g in
@[reducible] noncomputable def ec27162_7006_1_833 :
    Nat :=
  ec27162_7006_1_501 ec27162_7006_1_623

omit g in
@[reducible] noncomputable def ec27162_7006_1_838 :
    Nat :=
  ec27162_7006_1_58 ec27162_7006_1_799

omit g in
@[reducible] noncomputable def ec27162_7006_1_839 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_810

omit g in
@[reducible] noncomputable def ec27162_7006_1_840 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_801

omit g in
@[reducible] noncomputable def ec27162_7006_1_849 :
    Nat :=
  Nat.add ec27162_7006_1_549 ec27162_7006_1_639

omit g in
@[reducible] noncomputable def ec27162_7006_1_872 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec27162_7006_1_821

omit g in
@[reducible] noncomputable def ec27162_7006_1_902 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_849

omit g in
@[reducible] noncomputable def ec27162_7006_1_935 :
    Nat :=
  Nat.add ec27162_7006_1_734 ec27162_7006_1_529

omit g in
@[reducible] noncomputable def ec27162_7006_1_943 :
    Nat :=
  Nat.add ec27162_7006_1_812 ec27162_7006_1_301

omit g in
@[reducible] noncomputable def ec27162_7006_1_988 :
    Nat :=
  Nat.add ec27162_7006_1_637 ec27162_7006_1_771

omit g in
@[reducible] noncomputable def ec27162_7006_1_1045 :
    Nat :=
  ec27162_7006_1_58 ec27162_7006_1_988

omit g in
@[reducible] noncomputable def ec27162_7006_1_1095 :
    Nat :=
  Nat.add ec27162_7006_1_440 ec27162_7006_1_935

omit g in
@[reducible] noncomputable def ec27162_7006_1_1161 :
    Nat :=
  Nat.add ec27162_7006_1_603 ec27162_7006_1_943

omit g in
@[reducible] noncomputable def ec27162_7006_1_1231 :
    Nat :=
  Nat.add ec27162_7006_1_833 ec27162_7006_1_840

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

theorem ec74239_1292_1_151 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1292_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1292_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1292_1_149

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


