-- Prove2me | Definitions.hex_1a.hex_7f.Def_OAIQ844VE137
-- name    : OAIQ844VE137
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:23.872932+00:00
-- url     : https://prove2.me/theorems/1a7fad84-dba5-5f1a-9959-1884839615fb
-- title:
--   Definitions bundle OAIQ844VE137 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 76 declarations of OpenAI's Lean: 10 definitions and 66 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_23`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_24`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_40`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_42`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_46`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_47`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_59`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_78`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.input`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_56`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE117`, `OAIQ844VE118` and `OAIQ844VE119` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE148`, `OAIQ844VE154`, `OAIQ844VE155`, `OAIQ844VE156`, `OAIQ844VE157` and `OAIQ844VE158`.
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
import Definitions.hex_67.hex_bd.Def_OAIQ844VE117
import Definitions.hex_03.hex_27.Def_OAIQ844VE118
import Definitions.hex_17.hex_27.Def_OAIQ844VE119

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

local notation "R" => WP (Option a.ι) a.s (ZMod p)

/-! ## Digit substitution -/

variable (p) in
def input (i : Option a.ι) : MvPolynomial a.Axis (W p a.s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (a.code i)

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_23 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_24 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_40 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_3569_1_23 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_3569_1_23 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_42 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_3569_1_23 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_3569_1_23 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_46 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_3569_1_23 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_47 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → {«R» : Type} → Fact (Nat.Prime p) → CommRing.{0} «R» → CommRing.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_3569_1_23 B K H a) «R») :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.W.instCommRing.{0} p (ec73929_3569_1_23 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_59 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_7 (ec73929_3569_1_23 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_78 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddZeroClass.{0} (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finsupp.instAddZeroClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)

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
theorem ec27162_3608_1_309 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_10 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_67) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_67 (ec27162_3608_1_10 A) (ec27162_3608_1_198 A) (ec27162_3608_1_303 A B)

omit g in
theorem ec27162_3608_1_313 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) ec27162_3608_1_40 ec27162_3608_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) (Nat.add ec27162_3608_1_138 ec27162_3608_1_111) :=
  fun (A B : Real) ↦ ec27162_3608_1_266 A B (ec27162_3608_1_10 A) ec27162_3608_1_40 ec27162_3608_1_138 ec27162_3608_1_111 (ec27162_3608_1_309 A B)

omit g in
theorem ec27162_3608_1_329 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_23 ec27162_3608_1_98 :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_23 ec27162_3608_1_96 ec27162_3608_1_98 (ec27162_3608_1_326 A B)

omit g in
theorem ec27162_3608_1_334 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) ec27162_3608_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_7) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_7 ec27162_3608_1_79 ec27162_3608_1_63 (ec27162_3608_1_329 A B)

omit g in
theorem ec27162_3608_1_336 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_7 ec27162_3608_1_63 :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_7 ec27162_3608_1_79 ec27162_3608_1_63 (ec27162_3608_1_329 A B)

omit g in
theorem ec27162_3608_1_338 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) ec27162_3608_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 (nat_lit 1)) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294967295718122239800)) (ec27162_3608_1_336 A B)

omit g in
theorem ec27162_3608_1_342 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_3608_1_28) (Nat.mul (nat_lit 1048576) ec27162_3608_1_104) :=
  fun (A B : Real) ↦ ec27162_3608_1_268 A B (nat_lit 1048576) (ec27162_3608_1_338 A B)

omit g in
theorem ec27162_3608_1_356 :
    ∀ (A B : Real), @Eq.{1} Real ec27162_3608_1_14 ec27162_3608_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_162 ec27162_3608_1_109) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_263 A B ec27162_3608_1_14 ec27162_3608_1_79 ec27162_3608_1_162 ec27162_3608_1_109 (ec27162_3608_1_256 A B ec27162_3608_1_91 ec27162_3608_1_14 (ec27162_3608_1_246 A B) (ec27162_3608_1_277 A B)) (ec27162_3608_1_334 A B)

omit g in
theorem ec27162_3608_1_357 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_162 ec27162_3608_1_109) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_356 A B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_3608_1_362 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 3276799)) ec27162_3608_1_192) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_192 Bool.false (nat_lit 3276799) (ec27162_3608_1_357 A B)

omit g in
theorem ec27162_3608_1_366 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) ec27162_3608_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_195 ec27162_3608_1_232) (Bool.or Bool.false Bool.false) :=
  fun (A B : Real) ↦ ec27162_3608_1_259 A B ec27162_3608_1_195 ec27162_3608_1_232 Bool.false Bool.false (ec27162_3608_1_362 A B)

omit g in
theorem ec27162_3608_1_376 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) (Nat.add ec27162_3608_1_139 ec27162_3608_1_111) :=
  fun (A B : Real) ↦ ec27162_3608_1_306 A B (ec27162_3608_1_342 A B)

omit g in
theorem ec27162_3608_1_379 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) (Nat.add ec27162_3608_1_138 ec27162_3608_1_111) :=
  fun (A B : Real) ↦ ec27162_3608_1_313 A B (ec27162_3608_1_342 A B)

omit g in
theorem ec27162_3608_1_397 :
    ∀ (A B : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_20 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_155 ec27162_3608_1_185) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_287 A B (ec27162_3608_1_379 A B)

omit g in
theorem ec27162_3608_1_398 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_155 ec27162_3608_1_185) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_397 A B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_3608_1_10 A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_10 A) (ec27162_3608_1_8 A).1))

omit g in
theorem ec27162_3608_1_399 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_217) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_217 Bool.true (nat_lit 1638399) (ec27162_3608_1_398 A B)

omit g in
theorem ec27162_3608_1_400 :
    ∀ (A B : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_71 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_150 ec27162_3608_1_186) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_300 A B (ec27162_3608_1_376 A B)

omit g in
theorem ec27162_3608_1_401 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) ec27162_3608_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_219 ec27162_3608_1_229) (Bool.or Bool.true Bool.false) :=
  fun (A B : Real) ↦ ec27162_3608_1_259 A B ec27162_3608_1_219 ec27162_3608_1_229 Bool.true Bool.false (ec27162_3608_1_399 A B)

omit g in
theorem ec27162_3608_1_407 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_150 ec27162_3608_1_186) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_400 A B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_3608_1_68 A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_68 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) (Nat.add ec27162_3608_1_61 ec27162_3608_1_128) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_68 A) (nat_lit 0) (ec27162_3608_1_41 ec27162_3608_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_3608_1_130 A)) (ec27162_3608_1_126 A ec27162_3608_1_22 (ec27162_3608_1_68 A) (ec27162_3608_1_72 A) (ec27162_3608_1_129 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_3608_1_131 A ec27162_3608_1_61 ec27162_3608_1_128 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_3608_1_130 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_3608_1_28 (nat_lit 0) ec27162_3608_1_51 (ec27162_3608_1_132 A) (ec27162_3608_1_127 A (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_3608_1_226 A)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec27162_3608_1_131 A ec27162_3608_1_66 ec27162_3608_1_95 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_3608_1_130 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (nat_lit 0) ec27162_3608_1_59 (ec27162_3608_1_132 A) (ec27162_3608_1_127 A ec27162_3608_1_1 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_60 (ec27162_3608_1_205 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_274 A D κ H c B K g) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_3608_1_130 A) (ec27162_3608_1_54 A) (ec27162_3608_1_68 A) ec27162_3608_1_81 ec27162_3608_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_3608_1_130 A) ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_45 ec27162_3608_1_58 (ec27162_3608_1_126 A (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_3608_1_226 A)) (ec27162_3608_1_126 A ec27162_3608_1_1 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_60 (ec27162_3608_1_205 A))) (ec27162_3608_1_127 A ec27162_3608_1_22 (ec27162_3608_1_68 A) (ec27162_3608_1_72 A) (ec27162_3608_1_129 A)) (ec27162_3608_1_53 A)))))))

omit g in
theorem ec27162_3608_1_410 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_3608_1_216) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_265 A B ec27162_3608_1_216 Bool.true (nat_lit 24) (ec27162_3608_1_407 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_418 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_219 ec27162_3608_1_229) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_401 A B (ec27162_3608_1_365 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_420 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) ec27162_3608_1_248 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_242 ec27162_3608_1_248) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_259 A B ec27162_3608_1_242 ec27162_3608_1_248 Bool.true Bool.true (ec27162_3608_1_418 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_880 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_236 (ec27162_4222_1_798 A)

omit g in
theorem ec27162_4222_1_884 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_250 (ec27162_4222_1_798 A)

omit g in
theorem ec27162_4222_1_899 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_229 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805

omit g in
theorem ec27162_4222_1_907 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_229 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805

omit g in
theorem ec27162_4222_1_909 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805

omit g in
theorem ec27162_4222_1_916 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 ec27162_4222_1_144 ec27162_4222_1_839 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839

omit g in
theorem ec27162_4222_1_919 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839

omit g in
theorem ec27162_4222_1_921 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839

omit g in
theorem ec27162_4222_1_922 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838

omit g in
theorem ec27162_4222_1_923 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838

omit g in
theorem ec27162_4222_1_926 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 ec27162_4222_1_158 ec27162_4222_1_838 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838

omit g in
theorem ec27162_4222_1_928 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838

omit g in
theorem ec27162_4222_1_931 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839

omit g in
theorem ec27162_4222_1_934 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_927 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_927 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_927

omit g in
theorem ec27162_4222_1_935 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_924 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_924 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_924

omit g in
theorem ec27162_4222_1_936 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_927 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_927 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_927

omit g in
theorem ec27162_4222_1_937 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_924 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_924 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_924

omit g in
theorem ec27162_4222_1_939 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_927 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_927 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_927

omit g in
theorem ec27162_4222_1_990 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629173657604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629173657604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_78 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)

omit g in
theorem ec27162_4222_1_993 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629173657604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629173657604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_78 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)

omit g in
theorem ec27162_4222_1_996 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)

omit g in
theorem ec27162_4222_1_999 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_995 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_995 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_995 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_995 A D κ H c S)

omit g in
theorem ec27162_4222_1_1040 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 ec27162_4222_1_983 d t :=
  ec27162_4222_1_205 ec27162_4222_1_983

omit g in
theorem ec27162_4222_1_1048 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_1044 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_1044 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_1044

omit g in
theorem ec27162_4222_1_1064 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_121 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1066 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1067 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_121 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1070 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1083 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1063 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1063 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1063 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1209 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)

omit g in
theorem ec27162_4222_1_1210 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)

omit g in
theorem ec27162_4222_1_1211 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_72 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)

omit g in
theorem ec27162_4222_1_1217 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1208 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1208 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1208 A D κ H c S)

omit g in
theorem ec27162_4222_1_1248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 ec27162_4222_1_159 ec27162_4222_1_610 :=
  ec27162_4222_1_909 ec27162_4222_1_159 ec27162_4222_1_61 ec27162_4222_1_610 ec27162_4222_1_902

omit g in
theorem ec27162_4222_1_1256 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 ec27162_4222_1_81 ec27162_4222_1_695 :=
  ec27162_4222_1_928 ec27162_4222_1_81 ec27162_4222_1_59 ec27162_4222_1_695 ec27162_4222_1_926

omit g in
theorem ec27162_4222_1_1260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 ec27162_4222_1_64 ec27162_4222_1_685 :=
  ec27162_4222_1_921 ec27162_4222_1_64 ec27162_4222_1_57 ec27162_4222_1_685 ec27162_4222_1_916

omit g in
theorem ec27162_4222_1_1293 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec27162_4222_1_1116 A D κ H c S) (ec27162_4222_1_1116 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_1116 A D κ H c S)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_1116 A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec27162_4222_1_1116 A D κ H c S) (ec27162_4222_1_1116 A D κ H c S)

omit g in
theorem ec27162_4222_1_1297 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) ec27162_4222_1_47 ec27162_4222_1_275 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S) ec27162_4222_1_47 (ec27162_4222_1_766 A D κ H c S) ec27162_4222_1_275 (ec27162_4222_1_996 A D κ H c S)

omit g in
theorem ec27162_4222_1_1326 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) ec27162_4222_1_70 (ec27162_4222_1_961 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1066 A D κ H c B S ec27162_4222_1_70 B (ec27162_4222_1_961 A D κ H c S) (ec27162_4222_1_1070 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1331 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_122 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_767 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec27162_4222_1_1286 A)

omit g in
theorem ec27162_4222_1_1339 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 ec27162_4222_1_71 ec27162_4222_1_465 :=
  ec27162_4222_1_909 ec27162_4222_1_71 ec27162_4222_1_59 ec27162_4222_1_465 ec27162_4222_1_1248

omit g in
theorem ec27162_4222_1_1349 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 ec27162_4222_1_16 ec27162_4222_1_276 :=
  ec27162_4222_1_921 ec27162_4222_1_16 ec27162_4222_1_475 ec27162_4222_1_276 ec27162_4222_1_1260

omit g in
theorem ec27162_4222_1_1350 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 ec27162_4222_1_36 ec27162_4222_1_332 :=
  ec27162_4222_1_928 ec27162_4222_1_36 ec27162_4222_1_475 ec27162_4222_1_332 ec27162_4222_1_1256

omit g in
theorem ec27162_4222_1_1384 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 ec27162_4222_1_32 ec27162_4222_1_301 :=
  ec27162_4222_1_909 ec27162_4222_1_32 ec27162_4222_1_58 ec27162_4222_1_301 ec27162_4222_1_1339

end Setup

/-! ## Target -/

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

@[reducible] noncomputable def ec74239_1292_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_38

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


