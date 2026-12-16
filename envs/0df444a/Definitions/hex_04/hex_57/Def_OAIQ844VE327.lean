-- Prove2me | Definitions.hex_04.hex_57.Def_OAIQ844VE327
-- name    : OAIQ844VE327
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:28:57.261959+00:00
-- url     : https://prove2.me/theorems/0457e6f5-8835-5f93-bafe-b8917ef83e0a
-- title:
--   Definitions bundle OAIQ844VE327 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 75 declarations of OpenAI's Lean: 13 definitions and 62 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_359`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_388`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_434`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_535`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_597`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE303`, `OAIQ844VE304`, `OAIQ844VE305`, `OAIQ844VE306` and `OAIQ844VE307` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE335` and `OAIQ844VE342`.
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
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_15.hex_9b.Def_OAIQ844VE303
import Definitions.hex_19.hex_3f.Def_OAIQ844VE304
import Definitions.hex_0b.hex_e5.Def_OAIQ844VE305
import Definitions.hex_d8.hex_a6.Def_OAIQ844VE306
import Definitions.hex_a0.hex_cf.Def_OAIQ844VE307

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

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_67 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.sum (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27162_7006_1_2563 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_141) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_141 ec27162_7006_1_86 ec27162_7006_1_784 (ec27162_7006_1_2551 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2564 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) ec27162_7006_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_141) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_141 ec27162_7006_1_86 ec27162_7006_1_784 (ec27162_7006_1_2551 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2570 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_89 ec27162_7006_1_1393 → @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1098 ec27162_7006_1_1393) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2099 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_89 ec27162_7006_1_1098 ec27162_7006_1_1393 (ec27162_7006_1_2550 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2588 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_287) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_46) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_46 ec27162_7006_1_287 ec27162_7006_1_475 (ec27162_7006_1_2565 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2589 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_46 ec27162_7006_1_475 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_46 ec27162_7006_1_287 ec27162_7006_1_475 (ec27162_7006_1_2565 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2606 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1051716)) (ec27162_7006_1_2589 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2608 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq.{1} Real ec27162_7006_1_287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1061 (nat_lit 0)) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S ec27162_7006_1_287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_1061 (nat_lit 0) (ec27162_7006_1_2588 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2625 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1061 (nat_lit 0)) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2608 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_2090 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2626 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1061 (nat_lit 0)) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2625 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit g in
theorem ec27162_7006_1_2640 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_1036) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2101 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_1036 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_2090 A D κ H c B K S)) (ec27162_7006_1_2606 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2641 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_1036) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2640 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_7006_1_2642 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_85 ec27162_7006_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1430 ec27162_7006_1_1084) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S ec27162_7006_1_85 ec27162_7006_1_148 ec27162_7006_1_1430 ec27162_7006_1_1084 (ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_965 ec27162_7006_1_85 (ec27162_7006_1_2078 A D κ H c B K S) (ec27162_7006_1_2088 A D κ H c B K S)) (ec27162_7006_1_2563 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2643 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1430 ec27162_7006_1_1084) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2642 A D κ H c B K S ec27162_7006_1_39

omit g in
theorem ec27162_7006_1_2652 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 2828)) ec27162_7006_1_1056) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1056 Bool.true (nat_lit 2828) (ec27162_7006_1_2641 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2653 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1634) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1634 Bool.false (nat_lit 12799) (ec27162_7006_1_2643 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2659 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1641 ec27162_7006_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1641 ec27162_7006_1_1749 Bool.false Bool.false (ec27162_7006_1_2653 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2662 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1098 ec27162_7006_1_1393) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2570 A D κ H c B K S (ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_911 ec27162_7006_1_89 (ec27162_7006_1_2074 A D κ H c B K S) (ec27162_7006_1_2185 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2663 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1098 ec27162_7006_1_1393) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2662 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_7006_1_2674 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1632) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1632 Bool.false (nat_lit 12799) (ec27162_7006_1_2663 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2712 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1125 B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1421 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2218 A D κ H c B K S (ec27162_7006_1_2619 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2742 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1706 ec27162_7006_1_1637) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2449 A D κ H c B K S (ec27162_7006_1_2674 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2749 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1896 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1885 ec27162_7006_1_1896) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1885 ec27162_7006_1_1896 Bool.false Bool.false (ec27162_7006_1_2742 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2750 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1668 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1551 ec27162_7006_1_1668) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1551 ec27162_7006_1_1668 Bool.false Bool.false (ec27162_7006_1_2745 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2767 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1690 ec27162_7006_1_1090) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2602 A D κ H c B K S g (ec27162_7006_1_2652 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2771 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_86 ec27162_7006_1_480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1638 ec27162_7006_1_1071) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2675 A D κ H c B K S (ec27162_7006_1_2564 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2772 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1638 ec27162_7006_1_1071) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2771 A D κ H c B K S ec27162_7006_1_503

omit g in
theorem ec27162_7006_1_2774 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1697 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1784 ec27162_7006_1_1697) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1784 ec27162_7006_1_1697 Bool.true Bool.true (ec27162_7006_1_2767 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2776 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1743) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1743 Bool.false (nat_lit 12799) (ec27162_7006_1_2772 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2782 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1295 ec27162_7006_1_1650) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2530 A D κ H c B K S (ec27162_7006_1_2712 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2828 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1551 ec27162_7006_1_1668) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2750 A D κ H c B K S (ec27162_7006_1_2637 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2829 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1898 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1840 ec27162_7006_1_1898) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1840 ec27162_7006_1_1898 Bool.false Bool.true (ec27162_7006_1_2828 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2834 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1641 ec27162_7006_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2659 A D κ H c B K S (ec27162_7006_1_2776 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2842 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1295 ec27162_7006_1_1650) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2782 A D κ H c B K S (ec27162_7006_1_2816 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2843 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1780) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1780 Bool.true (nat_lit 12799) (ec27162_7006_1_2842 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2847 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1885 ec27162_7006_1_1896) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2749 A D κ H c B K S (ec27162_7006_1_2834 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2854 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1824 ec27162_7006_1_1785) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2723 A D κ H c B K S g (ec27162_7006_1_2843 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2855 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1969 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1940 ec27162_7006_1_1969) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1940 ec27162_7006_1_1969 Bool.true Bool.false (ec27162_7006_1_2854 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2934 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271 → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271) ↦ ec27162_7006_1_2901 A D κ H c B K S (ec27162_7006_1_2889 A D κ H c B K S (ec27162_7006_1_2909 A D κ H c B K S (ec27162_7006_1_2913 A D κ H c B K S g (ec27162_7006_1_2890 A D κ H c B K S (ec27162_7006_1_2892 A D κ H c B K S (ec27162_7006_1_2872 A D κ H c S (ec27162_7006_1_2933 A D κ H c S h))) (ec27162_7006_1_2899 A D κ H c B K S (ec27162_7006_1_2932 A D κ H c B K S h))))) (ec27162_7006_1_2900 A D κ H c B K S)) (ec27162_7006_1_2891 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2939 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S)) ↦ ec27162_7006_1_2901 A D κ H c B K S (ec27162_7006_1_2889 A D κ H c B K S (ec27162_7006_1_2909 A D κ H c B K S (ec27162_7006_1_2913 A D κ H c B K S g (ec27162_7006_1_2890 A D κ H c B K S (ec27162_7006_1_2892 A D κ H c B K S (ec27162_7006_1_2872 A D κ H c S (ec27162_7006_1_2937 A D κ H c S h))) (ec27162_7006_1_2899 A D κ H c B K S (ec27162_7006_1_2938 A D κ H c B K S h))))) (ec27162_7006_1_2900 A D κ H c B K S)) (ec27162_7006_1_2891 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2940 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271 (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271) ↦ ec27162_7006_1_2896 A D κ H c B K S (ec27162_7006_1_2905 A D κ H c B K S (ec27162_7006_1_2903 A D κ H c B K S (ec27162_7006_1_2895 A D κ H c B K S (ec27162_7006_1_2906 A D κ H c B K S (ec27162_7006_1_2916 A D κ H c B K S h (ec27162_7006_1_2934 A D κ H c B K S g h_1))) (ec27162_7006_1_2894 A D κ H c B K S)) (ec27162_7006_1_2915 A D κ H c B K S g)) (ec27162_7006_1_2911 A D κ H c B K S g (ec27162_7006_1_2912 A D κ H c B K S g (ec27162_7006_1_2898 A D κ H c B K S (ec27162_7006_1_2904 A D κ H c B K S (ec27162_7006_1_2902 A D κ H c B K S (ec27162_7006_1_2934 A D κ H c B K S g h_1))) (ec27162_7006_1_2888 A D κ H c B K S (ec27162_7006_1_2914 A D κ H c B K S g (ec27162_7006_1_2907 A D κ H c B K S (ec27162_7006_1_2908 A D κ H c B K S (ec27162_7006_1_2893 A D κ H c B K S (ec27162_7006_1_2886 A D κ H c B K S (ec27162_7006_1_2887 A D κ H c B K S (ec27162_7006_1_2932 A D κ H c B K S h_1)) (ec27162_7006_1_2897 A D κ H c B K S (ec27162_7006_1_2933 A D κ H c S h_1)))))))))))) (@Eq.refl.{1} Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S)) ↦ ec27162_7006_1_2896 A D κ H c B K S (ec27162_7006_1_2905 A D κ H c B K S (ec27162_7006_1_2903 A D κ H c B K S (ec27162_7006_1_2895 A D κ H c B K S (ec27162_7006_1_2906 A D κ H c B K S (ec27162_7006_1_2916 A D κ H c B K S h (ec27162_7006_1_2939 A D κ H c B K S g h_1))) (ec27162_7006_1_2894 A D κ H c B K S)) (ec27162_7006_1_2915 A D κ H c B K S g)) (ec27162_7006_1_2911 A D κ H c B K S g (ec27162_7006_1_2912 A D κ H c B K S g (ec27162_7006_1_2898 A D κ H c B K S (ec27162_7006_1_2904 A D κ H c B K S (ec27162_7006_1_2902 A D κ H c B K S (ec27162_7006_1_2939 A D κ H c B K S g h_1))) (ec27162_7006_1_2888 A D κ H c B K S (ec27162_7006_1_2914 A D κ H c B K S g (ec27162_7006_1_2907 A D κ H c B K S (ec27162_7006_1_2908 A D κ H c B K S (ec27162_7006_1_2893 A D κ H c B K S (ec27162_7006_1_2886 A D κ H c B K S (ec27162_7006_1_2887 A D κ H c B K S (ec27162_7006_1_2938 A D κ H c B K S h_1)) (ec27162_7006_1_2897 A D κ H c B K S (ec27162_7006_1_2937 A D κ H c S h_1)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2941 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (ec27162_7006_1_2940 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2942 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (by have ec_h := (ec27162_7006_1_2941 A D κ H c B K S g); (try unfold Int.cast Real.instIntCast HMul.hMul instHMul Int.instMul HPow.hPow instHPow NPow.toPow Monoid.toNPow Int.instMonoid Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.d at ec_h); exact ec_h)

omit g in
theorem ec27162_7006_1_2943 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))) → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))) (ec27162_7006_1_2942 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_2889 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K) (Nat.add ec27162_8072_1_690 ec27162_8072_1_1071) (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_278 (nat_lit 1)) (nat_lit 0) (ec27162_8072_1_1274 K (nat_lit 1) (ec27162_8072_1_266 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_8072_1_2087 K)) (ec27162_8072_1_1282 K) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1276 K) ec27162_8072_1_690 ec27162_8072_1_1071 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_1276 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_111 K) (nat_lit 0) ec27162_8072_1_458 (ec27162_8072_1_1282 K) (ec27162_8072_1_1274 K ec27162_8072_1_79 (ec27162_8072_1_111 K) (ec27162_8072_1_741 K) (ec27162_8072_1_1273 K)) (ec27162_8072_1_1729 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_1276 K) (ec27162_8072_1_266 K) (ec27162_8072_1_155 K) ec27162_8072_1_356 ec27162_8072_1_541 (ec27162_8072_1_1277 K (nat_lit 1) (ec27162_8072_1_266 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_8072_1_2087 K)) (ec27162_8072_1_1277 K ec27162_8072_1_79 (ec27162_8072_1_111 K) (ec27162_8072_1_741 K) (ec27162_8072_1_1273 K)) (ec27162_8072_1_127 K)))

omit g in
theorem ec27162_8072_1_3679 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2889 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3944 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3679 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4237 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3944 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4654 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4237 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4962 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4654 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5264 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4962 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5576 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5264 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5873 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5576 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6184 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5873 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6382 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6184 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6572 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6382 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6765 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6572 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6956 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6765 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7146 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6956 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7338 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7146 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7524 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7338 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7704 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_266 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7524 A D κ H c B K g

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

@[reducible] noncomputable def ec74239_1547_1_359 :
    Nat :=
  ec74239_1547_1_301 ec74239_1547_1_123

@[reducible] noncomputable def ec74239_1547_1_388 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_223

@[reducible] noncomputable def ec74239_1547_1_398 :
    Nat :=
  ec74239_1547_1_301 ec74239_1547_1_235

@[reducible] noncomputable def ec74239_1547_1_403 :
    Nat :=
  ec74239_1547_1_301 ec74239_1547_1_247

@[reducible] noncomputable def ec74239_1547_1_412 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_255

@[reducible] noncomputable def ec74239_1547_1_434 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_269

@[reducible] noncomputable def ec74239_1547_1_535 :
    Nat :=
  Nat.add ec74239_1547_1_359 ec74239_1547_1_434

@[reducible] noncomputable def ec74239_1547_1_536 :
    Nat :=
  Nat.add ec74239_1547_1_398 ec74239_1547_1_388

@[reducible] noncomputable def ec74239_1547_1_538 :
    Nat :=
  ec74239_1547_1_19 ec74239_1547_1_535

@[reducible] noncomputable def ec74239_1547_1_539 :
    Nat :=
  ec74239_1547_1_17 ec74239_1547_1_536

@[reducible] noncomputable def ec74239_1547_1_543 :
    Nat :=
  Nat.add ec74239_1547_1_403 ec74239_1547_1_412

@[reducible] noncomputable def ec74239_1547_1_547 :
    Nat :=
  ec74239_1547_1_17 ec74239_1547_1_543

@[reducible] noncomputable def ec74239_1547_1_597 :
    Nat :=
  Nat.add ec74239_1547_1_539 ec74239_1547_1_547

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


