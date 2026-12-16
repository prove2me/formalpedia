-- Prove2me | Definitions.hex_89.hex_d4.Def_OAIQ844VE282
-- name    : OAIQ844VE282
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:55:14.81801+00:00
-- url     : https://prove2.me/theorems/89d493a2-5113-59ab-9b35-5930dc88f700
-- title:
--   Definitions bundle OAIQ844VE282 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 45 declarations of OpenAI's Lean: 45 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE266`, `OAIQ844VE267`, `OAIQ844VE268` and `OAIQ844VE270` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE295`, `OAIQ844VE296`, `OAIQ844VE297` and `OAIQ844VE298`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3f.hex_b4.Def_OAIQ844VE266
import Definitions.hex_c9.hex_a0.Def_OAIQ844VE267
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268
import Definitions.hex_54.hex_d1.Def_OAIQ844VE270

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

omit g [Fact p.Prime] in
theorem ec73929_5836_1_583 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_525 B K H a p ec_h0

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

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_2099 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2110 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2111 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2130 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) ec27162_7006_1_121 (ec27162_7006_1_1664 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1876 A D κ H c B K S ec27162_7006_1_121 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1664 A D κ H c B K S) (ec27162_7006_1_2062 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2131 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) (Nat.add ec27162_7006_1_412 ec27162_7006_1_533) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1712 A D κ H c B K S (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_412 ec27162_7006_1_533 (ec27162_7006_1_1704 A D κ H c B K S ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1944 A D κ H c B K S)) (ec27162_7006_1_1708 A D κ H c B K S ec27162_7006_1_146 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_704 B) (ec27162_7006_1_1705 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2145 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) ec27162_7006_1_22 ec27162_7006_1_439 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1876 A D κ H c B K S ec27162_7006_1_22 (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_439 (ec27162_7006_1_2130 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2152 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S)) (Nat.add ec27162_7006_1_790 ec27162_7006_1_843) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_1605 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_341 (ec27162_7006_1_1686 A D κ H c B K S) (Nat.add ec27162_7006_1_790 ec27162_7006_1_843) ec27162_7006_1_295 (ec27162_7006_1_1605 A D κ H c B K S) ec27162_7006_1_452 (Nat.mul (nat_lit 256) ec27162_7006_1_543) (ec27162_7006_1_1713 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_353 (nat_lit 5865) (ec27162_7006_1_1708 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_7006_1_1995 A D κ H c B K S))) (ec27162_7006_1_1711 A D κ H c B K S (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_543 (nat_lit 256) (ec27162_7006_1_1704 A D κ H c B K S ec27162_7006_1_146 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_704 B) (ec27162_7006_1_1705 A D κ H c B K S))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2160 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) ec27162_7006_1_1448 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.add ec27162_7006_1_754 ec27162_7006_1_1448) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1882 A D κ H c B K S ec27162_7006_1_754 ec27162_7006_1_1448 Bool.false Bool.true (ec27162_7006_1_1883 A D κ H c B K S ec27162_7006_1_713 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1879 A D κ H c B K S) (ec27162_7006_1_151 H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_678 (nat_lit 0) (ec27162_7006_1_1878 A D κ H c B K S ec27162_7006_1_194 (ec27162_7006_1_151 H) (ec27162_7006_1_1847 A D κ H c B K S) (ec27162_7006_1_1875 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1879 A D κ H c B K S)) (ec27162_7006_1_250 (ec27162_7006_1_711 H) (Nat.add ec27162_7006_1_490 ec27162_7006_1_668) (ec27162_7006_1_151 H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_219 (nat_lit 0) (ec27162_7006_1_815 H (nat_lit 1) (ec27162_7006_1_151 H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_1371 H)) (ec27162_7006_1_822 H) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_813 H) ec27162_7006_1_490 ec27162_7006_1_668 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_813 H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_56 H) (nat_lit 0) ec27162_7006_1_298 (ec27162_7006_1_822 H) (ec27162_7006_1_815 H ec27162_7006_1_8 (ec27162_7006_1_56 H) (ec27162_7006_1_470 H) (ec27162_7006_1_816 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_47 K) (ec27162_7006_1_56 H) (ec27162_7006_1_1117 A D κ H c B K g) (ec27162_7006_1_1016 A D κ H c B K g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_813 H) (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) ec27162_7006_1_187 ec27162_7006_1_378 (ec27162_7006_1_814 H (nat_lit 1) (ec27162_7006_1_151 H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_1371 H)) (ec27162_7006_1_814 H ec27162_7006_1_8 (ec27162_7006_1_56 H) (ec27162_7006_1_470 H) (ec27162_7006_1_816 H)) (ec27162_7006_1_75 H))))))

omit g in
theorem ec27162_7006_1_2181 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S)) (Nat.add ec27162_7006_1_754 ec27162_7006_1_1448) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_1556 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_460 (ec27162_7006_1_1869 A D κ H c B K S) (Nat.add ec27162_7006_1_754 ec27162_7006_1_1448) ec27162_7006_1_295 (ec27162_7006_1_1556 A D κ H c B K S) ec27162_7006_1_557 (Nat.mul (nat_lit 256) ec27162_7006_1_638) (ec27162_7006_1_1881 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_458 (nat_lit 5865) (ec27162_7006_1_1874 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_7006_1_2145 A D κ H c B K S))) (ec27162_7006_1_1880 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_638 (nat_lit 256) (ec27162_7006_1_1878 A D κ H c B K S ec27162_7006_1_121 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1664 A D κ H c B K S) (ec27162_7006_1_2062 A D κ H c B K S))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2183 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.add ec27162_7006_1_547 ec27162_7006_1_916) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_1879 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_547 ec27162_7006_1_916 (ec27162_7006_1_1878 A D κ H c B K S ec27162_7006_1_22 (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_439 (ec27162_7006_1_2130 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_1879 A D κ H c B K S) (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_626 ec27162_7006_1_670 (ec27162_7006_1_1874 A D κ H c B K S ec27162_7006_1_121 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1664 A D κ H c B K S) (ec27162_7006_1_2062 A D κ H c B K S)) (ec27162_7006_1_1874 A D κ H c B K S ec27162_7006_1_194 (ec27162_7006_1_151 H) (ec27162_7006_1_1847 A D κ H c B K S) (ec27162_7006_1_1875 A D κ H c B K S)))

omit g in
theorem ec27162_7006_1_2184 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_1605 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.add ec27162_7006_1_564 ec27162_7006_1_622) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1879 A D κ H c B K S) ec27162_7006_1_295 (ec27162_7006_1_1605 A D κ H c B K S) ec27162_7006_1_564 ec27162_7006_1_622 (ec27162_7006_1_1880 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_464 (nat_lit 5865) (ec27162_7006_1_1878 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_7006_1_2145 A D κ H c B K S))) (ec27162_7006_1_1881 A D κ H c B K S (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_544 (nat_lit 256) (ec27162_7006_1_1874 A D κ H c B K S ec27162_7006_1_22 (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_439 (ec27162_7006_1_2130 A D κ H c B K S)))

omit g in
theorem ec27162_7006_1_2223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 (Nat.add ec27162_7006_1_949 ec27162_7006_1_1458) (Bool.or Bool.true Bool.true) :=
  ec27162_7006_1_1232 ec27162_7006_1_949 ec27162_7006_1_1458 Bool.true Bool.true (ec27162_7006_1_1222 ec27162_7006_1_923 Bool.true (nat_lit 12799) (ec27162_7006_1_1225 ec27162_7006_1_270 ec27162_7006_1_167 ec27162_7006_1_612 ec27162_7006_1_660 (ec27162_7006_1_1422 (nat_lit 69) ec27162_7006_1_1902) (ec27162_7006_1_1228 ec27162_7006_1_89 ec27162_7006_1_608 (nat_lit 100) (ec27162_7006_1_1197 ec27162_7006_1_130 ec27162_7006_1_89 ec27162_7006_1_727 ec27162_7006_1_1719)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 (Nat.add ec27162_7006_1_796 ec27162_7006_1_841) ec27162_7006_1_270 ec27162_7006_1_167 (Nat.mul (nat_lit 69) ec27162_7006_1_346) (Nat.mul (nat_lit 100) ec27162_7006_1_530) (ec27162_7006_1_1277 ec27162_7006_1_157 ec27162_7006_1_346 (nat_lit 69) (ec27162_7006_1_1268 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_7006_1_1867)) (ec27162_7006_1_1280 ec27162_7006_1_89 ec27162_7006_1_530 (nat_lit 100) (ec27162_7006_1_1260 ec27162_7006_1_128 ec27162_7006_1_89 ec27162_7006_1_961 ec27162_7006_1_1265)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1238 ec27162_7006_1_796 ec27162_7006_1_841 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1238 ec27162_7006_1_270 ec27162_7006_1_762 ec27162_7006_1_485 ec27162_7006_1_576 (ec27162_7006_1_1280 ec27162_7006_1_157 ec27162_7006_1_352 (nat_lit 69) (ec27162_7006_1_1260 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_7006_1_1867)) (ec27162_7006_1_1277 ec27162_7006_1_740 ec27162_7006_1_479 (nat_lit 100) (ec27162_7006_1_1268 ec27162_7006_1_50 ec27162_7006_1_740 ec27162_7006_1_420 ec27162_7006_1_1733)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1238 ec27162_7006_1_795 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1238 ec27162_7006_1_740 ec27162_7006_1_89 ec27162_7006_1_492 ec27162_7006_1_554 (ec27162_7006_1_1260 ec27162_7006_1_50 ec27162_7006_1_740 ec27162_7006_1_420 ec27162_7006_1_1733) (ec27162_7006_1_1268 ec27162_7006_1_128 ec27162_7006_1_89 ec27162_7006_1_961 ec27162_7006_1_1265) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec27162_7006_1_1232 ec27162_7006_1_908 ec27162_7006_1_1148 Bool.true Bool.false (ec27162_7006_1_1222 ec27162_7006_1_853 Bool.true (nat_lit 99) (ec27162_7006_1_1225 ec27162_7006_1_264 ec27162_7006_1_173 ec27162_7006_1_632 ec27162_7006_1_545 (ec27162_7006_1_1422 (nat_lit 20493) ec27162_7006_1_1902) (ec27162_7006_1_1228 ec27162_7006_1_98 ec27162_7006_1_407 (nat_lit 1280) (ec27162_7006_1_1197 (nat_lit 1) ec27162_7006_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_7006_1_1901)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 (Nat.add ec27162_7006_1_904 ec27162_7006_1_836) ec27162_7006_1_264 ec27162_7006_1_173 (Nat.mul (nat_lit 20493) ec27162_7006_1_409) (Nat.mul (nat_lit 1280) ec27162_7006_1_345) (ec27162_7006_1_1029 ec27162_7006_1_157 ec27162_7006_1_409 (nat_lit 20493) (ec27162_7006_1_998 ec27162_7006_1_61 ec27162_7006_1_157 ec27162_7006_1_312 ec27162_7006_1_1572)) (ec27162_7006_1_1024 ec27162_7006_1_98 ec27162_7006_1_345 (nat_lit 1280) (ec27162_7006_1_1001 (nat_lit 1) ec27162_7006_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_7006_1_1737)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1002 ec27162_7006_1_904 ec27162_7006_1_836 Bool.true Bool.false (ec27162_7006_1_1021 ec27162_7006_1_861 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1002 ec27162_7006_1_264 ec27162_7006_1_166 ec27162_7006_1_566 ec27162_7006_1_628 (ec27162_7006_1_1024 ec27162_7006_1_157 ec27162_7006_1_496 (nat_lit 20493) (ec27162_7006_1_1001 ec27162_7006_1_61 ec27162_7006_1_157 ec27162_7006_1_312 ec27162_7006_1_1572)) (ec27162_7006_1_1029 ec27162_7006_1_97 ec27162_7006_1_521 (nat_lit 12800) (ec27162_7006_1_998 ec27162_7006_1_127 ec27162_7006_1_97 ec27162_7006_1_731 ec27162_7006_1_1005)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 (Nat.add ec27162_7006_1_870 ec27162_7006_1_897) ec27162_7006_1_264 ec27162_7006_1_166 (Nat.mul (nat_lit 20493) ec27162_7006_1_357) (Nat.mul (nat_lit 12800) ec27162_7006_1_426) (ec27162_7006_1_1284 ec27162_7006_1_157 ec27162_7006_1_357 (nat_lit 20493) (ec27162_7006_1_1253 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_7006_1_1841)) (ec27162_7006_1_1278 ec27162_7006_1_97 ec27162_7006_1_426 (nat_lit 12800) (ec27162_7006_1_1239 ec27162_7006_1_26 ec27162_7006_1_97 ec27162_7006_1_416 ec27162_7006_1_1732)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1261 ec27162_7006_1_870 ec27162_7006_1_897 Bool.true Bool.false (ec27162_7006_1_1276 ec27162_7006_1_817 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1261 ec27162_7006_1_270 ec27162_7006_1_762 ec27162_7006_1_468 ec27162_7006_1_615 (ec27162_7006_1_1278 ec27162_7006_1_157 ec27162_7006_1_370 (nat_lit 69) (ec27162_7006_1_1239 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_7006_1_1841)) (ec27162_7006_1_1284 ec27162_7006_1_740 ec27162_7006_1_539 (nat_lit 100) (ec27162_7006_1_1253 ec27162_7006_1_147 ec27162_7006_1_740 ec27162_7006_1_730 ec27162_7006_1_1250)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec27162_7006_1_1276 ec27162_7006_1_854 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_7006_1_1261 ec27162_7006_1_773 ec27162_7006_1_180 ec27162_7006_1_614 ec27162_7006_1_524 (ec27162_7006_1_1278 ec27162_7006_1_740 ec27162_7006_1_570 (nat_lit 594) (ec27162_7006_1_1239 ec27162_7006_1_147 ec27162_7006_1_740 ec27162_7006_1_730 ec27162_7006_1_1250)) (ec27162_7006_1_1284 ec27162_7006_1_97 ec27162_7006_1_463 (nat_lit 256) (ec27162_7006_1_1253 ec27162_7006_1_26 ec27162_7006_1_97 ec27162_7006_1_416 ec27162_7006_1_1732)) ec27162_7006_1_518)))))) (ec27162_7006_1_1021 ec27162_7006_1_802 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1002 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_7006_1_97) ec27162_7006_1_98 ec27162_7006_1_602 ec27162_7006_1_310 (ec27162_7006_1_1024 ec27162_7006_1_97 ec27162_7006_1_528 (nat_lit 10) (ec27162_7006_1_1001 ec27162_7006_1_127 ec27162_7006_1_97 ec27162_7006_1_731 ec27162_7006_1_1005)) (ec27162_7006_1_998 (nat_lit 1) ec27162_7006_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_7006_1_1737) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec27162_7006_1_1222 ec27162_7006_1_1112 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_154 ec27162_7006_1_98) ec27162_7006_1_103 ec27162_7006_1_858 ec27162_7006_1_680 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27162_7006_1_1199 ec27162_7006_1_154 ec27162_7006_1_98 ec27162_7006_1_679 ec27162_7006_1_401 (ec27162_7006_1_1229 ec27162_7006_1_89 ec27162_7006_1_633 (nat_lit 10) (ec27162_7006_1_1219 ec27162_7006_1_130 ec27162_7006_1_89 ec27162_7006_1_727 ec27162_7006_1_1719)) (ec27162_7006_1_1219 (nat_lit 1) ec27162_7006_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_7006_1_1901)) (ec27162_7006_1_1197 ec27162_7006_1_249 ec27162_7006_1_103 ec27162_7006_1_882 ec27162_7006_1_1217) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit g in
theorem ec27162_7006_1_2244 :
    @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 ec27162_7006_1_164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 (Nat.add ec27162_7006_1_949 ec27162_7006_1_1458) ec27162_7006_1_295 ec27162_7006_1_164 (Nat.mul (nat_lit 5865) ec27162_7006_1_553) (Nat.mul (nat_lit 256) ec27162_7006_1_657) (ec27162_7006_1_1228 ec27162_7006_1_157 ec27162_7006_1_553 (nat_lit 5865) (ec27162_7006_1_1197 ec27162_7006_1_44 ec27162_7006_1_157 ec27162_7006_1_371 ec27162_7006_1_1843)) (ec27162_7006_1_1229 ec27162_7006_1_103 ec27162_7006_1_657 (nat_lit 256) (ec27162_7006_1_1219 ec27162_7006_1_249 ec27162_7006_1_103 ec27162_7006_1_882 ec27162_7006_1_1217)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec27162_7006_1_2223

omit g in
theorem ec27162_7006_1_2271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1403 (Nat.add ec27162_7006_1_427 ec27162_7006_1_623) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1403 ec27162_7006_1_295 ec27162_7006_1_164 ec27162_7006_1_427 ec27162_7006_1_623 (ec27162_7006_1_1418 ec27162_7006_1_157 ec27162_7006_1_359 (nat_lit 5865) (ec27162_7006_1_1406 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_7006_1_1922)) (ec27162_7006_1_1419 ec27162_7006_1_103 ec27162_7006_1_533 (nat_lit 256) (ec27162_7006_1_1400 ec27162_7006_1_146 ec27162_7006_1_103 ec27162_7006_1_1193 ec27162_7006_1_1404)) ec27162_7006_1_2244

omit g in
theorem ec27162_7006_1_2281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1403 ec27162_7006_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1403 (Nat.add ec27162_7006_1_833 ec27162_7006_1_840) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1403 ec27162_7006_1_833 ec27162_7006_1_840 Bool.true Bool.false ec27162_7006_1_2271

omit g in
theorem ec27162_7006_1_2304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1403 (Nat.add ec27162_7006_1_833 ec27162_7006_1_840) (Bool.or Bool.true Bool.false) :=
  ec27162_7006_1_2281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1403 ec27162_7006_1_801 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_7006_1_1403 ec27162_7006_1_103 ec27162_7006_1_980 ec27162_7006_1_543 ec27162_7006_1_495 (ec27162_7006_1_1406 ec27162_7006_1_146 ec27162_7006_1_103 ec27162_7006_1_1193 ec27162_7006_1_1404) (ec27162_7006_1_1400 ec27162_7006_1_15 ec27162_7006_1_980 ec27162_7006_1_419 ec27162_7006_1_1817) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec27162_7006_1_951 Bool.false (nat_lit 10000000000) (nat_lit 1) ec27162_7006_1_850)))

omit g in
theorem ec27162_7006_1_2338 :
    @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 ec27162_7006_1_1010 :=
  ec27162_7006_1_341 ec27162_7006_1_1348 ec27162_7006_1_1231 ec27162_7006_1_295 ec27162_7006_1_1010 ec27162_7006_1_452 ec27162_7006_1_591 (ec27162_7006_1_1419 ec27162_7006_1_157 ec27162_7006_1_353 (nat_lit 5865) (ec27162_7006_1_1400 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_7006_1_1922)) (ec27162_7006_1_1418 ec27162_7006_1_980 ec27162_7006_1_412 (nat_lit 256) (ec27162_7006_1_1406 ec27162_7006_1_15 ec27162_7006_1_980 ec27162_7006_1_419 ec27162_7006_1_1817)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_7006_1_2304

omit g in
theorem ec27162_7006_1_2369 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1395 B) (Nat.add ec27162_7006_1_427 ec27162_7006_1_623) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1395 B) ec27162_7006_1_295 ec27162_7006_1_1010 ec27162_7006_1_427 ec27162_7006_1_623 (ec27162_7006_1_1407 B ec27162_7006_1_157 ec27162_7006_1_359 (nat_lit 5865) (ec27162_7006_1_1389 B (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_7006_1_1894 B))) (ec27162_7006_1_1412 B ec27162_7006_1_980 ec27162_7006_1_533 (nat_lit 256) (ec27162_7006_1_1392 B ec27162_7006_1_146 ec27162_7006_1_980 (ec27162_7006_1_704 B) (ec27162_7006_1_1388 B))) ec27162_7006_1_2338

omit g in
theorem ec27162_7006_1_2378 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1395 B) ec27162_7006_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1395 B) (Nat.add ec27162_7006_1_833 ec27162_7006_1_840) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1395 B) ec27162_7006_1_833 ec27162_7006_1_840 Bool.true Bool.false (ec27162_7006_1_2369 B)

omit g in
theorem ec27162_7006_1_2981 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1227 A D κ H c S

omit g in
theorem ec27162_7006_1_2985 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1202 A D κ H c S

omit g in
theorem ec27162_7006_1_2986 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_8 (ec27162_7006_1_755 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1724 A D κ H c S

omit g in
theorem ec27162_7006_1_2988 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1211 A D κ H c S

omit g in
theorem ec27162_7006_1_2989 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1208 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1221 A D κ H c S

omit g in
theorem ec27162_7006_1_3008 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1658 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3024 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1754 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3029 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1653 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3035 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1752 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3039 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT B (ec27162_7006_1_1582 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_1597 A D κ H c B K S h

omit g in
theorem ec27162_7006_1_3048 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_8 (ec27162_7006_1_755 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2986 A D κ H c S

omit g in
theorem ec27162_7006_1_3049 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2981 A D κ H c S

omit g in
theorem ec27162_7006_1_3051 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2985 A D κ H c S

omit g in
theorem ec27162_7006_1_3052 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2988 A D κ H c S

omit g in
theorem ec27162_7006_1_3053 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1208 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2989 A D κ H c S

omit g in
theorem ec27162_7006_1_3056 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3008 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3057 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3024 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3059 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3035 A D κ H c B K S

omit g in
theorem ec27162_7006_1_3060 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_122 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3029 A D κ H c B K S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec24948_3334_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 (ec24948_3334_1_488 g) ec24948_3334_1_127 (ec24948_3334_1_488 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_188 (ec24948_3334_1_488 g)

theorem ec24948_3334_1_1085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_959 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_360 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_959 g) ec24948_3334_1_360) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_3334_1_41 (ec24948_3334_1_959 g) ec24948_3334_1_360

theorem ec24948_3334_1_1157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1142 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_3334_1_1142 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_12 (ec24948_3334_1_1142 g)

theorem ec24948_3334_1_1159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1143 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_3334_1_1143 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_12 (ec24948_3334_1_1143 g)

theorem ec24948_3334_1_1231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (ec24948_3334_1_421 g) (ec24948_3334_1_1144 g) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1144 g) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_421 g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_3334_1_38 (ec24948_3334_1_421 g) (ec24948_3334_1_1144 g)

theorem ec24948_3334_1_1448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1438 g) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1438 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_3334_1_18 (ec24948_3334_1_1438 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


