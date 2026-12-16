-- Prove2me | Definitions.hex_30.hex_f2.Def_OAIQ844VE278
-- name    : OAIQ844VE278
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:55:14.719645+00:00
-- url     : https://prove2.me/theorems/30f2cb1b-7d3f-51e6-bf27-fa9988bbcfec
-- title:
--   Definitions bundle OAIQ844VE278 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 77 declarations of OpenAI's Lean: 77 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE266`, `OAIQ844VE267`, `OAIQ844VE268` and `OAIQ844VE270` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE292`, `OAIQ844VE293` and `OAIQ844VE298`.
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
import Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
import Definitions.hex_3f.hex_b4.Def_OAIQ844VE266
import Definitions.hex_c9.hex_a0.Def_OAIQ844VE267
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268
import Definitions.hex_54.hex_d1.Def_OAIQ844VE270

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

omit g [Fact p.Prime] in
theorem ec73929_5836_1_627 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_563 B K H a p

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
theorem ec27162_7006_1_2138 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_548 (ec27162_7006_1_1961 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_548 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1961 A D κ H c B K S) (ec27162_7006_1_1981 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2157 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_864 (ec27162_7006_1_2052 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_864 (ec27162_7006_1_47 K) (ec27162_7006_1_2052 A D κ H c B K S) (ec27162_7006_1_2066 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2159 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_494 (ec27162_7006_1_1939 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_494 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1939 A D κ H c B K S) (ec27162_7006_1_2138 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2171 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_307 (ec27162_7006_1_1891 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_307 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1891 A D κ H c B K S) (ec27162_7006_1_2159 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2173 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_825 (ec27162_7006_1_2048 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_825 (ec27162_7006_1_175 K) (ec27162_7006_1_2048 A D κ H c B K S) (ec27162_7006_1_2157 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2182 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_253 (ec27162_7006_1_1810 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_253 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1810 A D κ H c B K S) (ec27162_7006_1_2171 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2189 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_107 (ec27162_7006_1_1788 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_107 ec27162_7006_1_287 (ec27162_7006_1_1788 A D κ H c B K S) (ec27162_7006_1_2182 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2191 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_787 (ec27162_7006_1_2031 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_787 (ec27162_7006_1_56 H) (ec27162_7006_1_2031 A D κ H c B K S) (ec27162_7006_1_2173 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2192 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_51 (ec27162_7006_1_1464 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1976 A D κ H c B K S ec27162_7006_1_51 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1464 H B K) (ec27162_7006_1_2189 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2198 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_778 (ec27162_7006_1_2003 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_778 (ec27162_7006_1_596 H K) (ec27162_7006_1_2003 A D κ H c B K S) (ec27162_7006_1_2191 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2205 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_738 (ec27162_7006_1_1991 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_738 ec27162_7006_1_85 (ec27162_7006_1_1991 A D κ H c B K S) (ec27162_7006_1_2198 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2213 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_696 (ec27162_7006_1_1986 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_696 (ec27162_7006_1_151 H) (ec27162_7006_1_1986 A D κ H c B K S) (ec27162_7006_1_2205 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2214 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1520 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1267 ec27162_7006_1_794) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1982 A D κ H c B K S (ec27162_7006_1_1520 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) ec27162_7006_1_1267 ec27162_7006_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_1980 A D κ H c B K S) (ec27162_7006_1_1449 H B K) (ec27162_7006_1_702 A D κ H c S) ec27162_7006_1_829 ec27162_7006_1_845 (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_494 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1939 A D κ H c B K S) (ec27162_7006_1_2138 A D κ H c B K S)) (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_548 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1961 A D κ H c B K S) (ec27162_7006_1_1981 A D κ H c B K S))) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_307 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1891 A D κ H c B K S) (ec27162_7006_1_2159 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2236 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (ec27162_7006_1_6 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_587) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_587 (ec27162_7006_1_6 K) (ec27162_7006_1_1722 B K) (ec27162_7006_1_2216 B K)

omit g in
theorem ec27162_7006_1_2240 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_1542 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_671) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_671 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1945 A D κ H c B K S) (ec27162_7006_1_2213 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2241 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_671 (ec27162_7006_1_1945 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_671 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1945 A D κ H c B K S) (ec27162_7006_1_2213 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2269 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1434 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_769 ec27162_7006_1_675) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1982 A D κ H c B K S (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1446 H B K) ec27162_7006_1_769 ec27162_7006_1_675 (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_253 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1810 A D κ H c B K S) (ec27162_7006_1_2171 A D κ H c B K S)) (ec27162_7006_1_1977 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1446 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec27162_7006_1_2192 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2272 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_769 ec27162_7006_1_675) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2269 A D κ H c B K S (ec27162_7006_1_1374 H B K)

omit g in
theorem ec27162_7006_1_2278 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_634 (ec27162_7006_1_1899 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_634 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1899 H B K) (ec27162_7006_1_2241 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2286 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_344) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_344 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1375 B K) (ec27162_7006_1_2260 B K)

omit g in
theorem ec27162_7006_1_2299 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1028 ec27162_7006_1_1678) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1983 A D κ H c B K S ec27162_7006_1_1028 ec27162_7006_1_1678 Bool.false Bool.false (ec27162_7006_1_2272 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2308 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (ec27162_7006_1_313 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_239) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_239 (ec27162_7006_1_313 B K) ec27162_7006_1_1173 (ec27162_7006_1_2288 B K)

omit g in
theorem ec27162_7006_1_2314 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_586 (ec27162_7006_1_1865 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_586 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1865 H B K) (ec27162_7006_1_2278 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2315 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_1181 B K) ec27162_7006_1_1477 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1129 B K) (ec27162_7006_1_1181 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1054 ec27162_7006_1_1477) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2019 B K (ec27162_7006_1_1129 B K) (ec27162_7006_1_1181 B K) ec27162_7006_1_1054 ec27162_7006_1_1477 (ec27162_7006_1_2286 B K)

omit g in
theorem ec27162_7006_1_2328 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_124) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_124 ec27162_7006_1_741 ec27162_7006_1_785 (ec27162_7006_1_2307 B K)

omit g in
theorem ec27162_7006_1_2329 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) ec27162_7006_1_741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 ec27162_7006_1_124) :=
  fun (B K : Real) ↦ ec27162_7006_1_2015 B K ec27162_7006_1_124 ec27162_7006_1_741 ec27162_7006_1_785 (ec27162_7006_1_2307 B K)

omit g in
theorem ec27162_7006_1_2343 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_428 (ec27162_7006_1_1811 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_428 (ec27162_7006_1_906 B) (ec27162_7006_1_1811 H B K) (ec27162_7006_1_2314 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2346 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_297) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 ec27162_7006_1_19) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K ec27162_7006_1_19 ec27162_7006_1_297 ec27162_7006_1_484 (ec27162_7006_1_2330 B K)

omit g in
theorem ec27162_7006_1_2350 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_741)) (Nat.mul (nat_lit 594) ec27162_7006_1_993) :=
  fun (B K : Real) ↦ ec27162_7006_1_2022 B K ec27162_7006_1_741 ec27162_7006_1_993 (nat_lit 594) (ec27162_7006_1_2328 B K)

omit g in
theorem ec27162_7006_1_2351 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) ec27162_7006_1_95 ec27162_7006_1_1323 → @Eq.{1} Real ec27162_7006_1_95 ec27162_7006_1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_993 ec27162_7006_1_1323) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K ec27162_7006_1_741 ec27162_7006_1_95 ec27162_7006_1_993 ec27162_7006_1_1323 (ec27162_7006_1_2328 B K)

omit g in
theorem ec27162_7006_1_2363 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec27162_7006_1_2013 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 222732412)) (ec27162_7006_1_2347 B K)

omit g in
theorem ec27162_7006_1_2368 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_6 K) ec27162_7006_1_1105 → @LE.le.{0} Real Real.instLE ec27162_7006_1_297 (ec27162_7006_1_6 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_954 ec27162_7006_1_1105) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2020 B K ec27162_7006_1_297 (ec27162_7006_1_6 K) ec27162_7006_1_954 ec27162_7006_1_1105 (ec27162_7006_1_2346 B K)

omit g in
theorem ec27162_7006_1_2370 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_92) ec27162_7006_1_1357 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1023 ec27162_7006_1_1357) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2020 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_92) ec27162_7006_1_1023 ec27162_7006_1_1357 (ec27162_7006_1_2350 B K)

omit g in
theorem ec27162_7006_1_2374 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_303 (ec27162_7006_1_1789 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_303 (ec27162_7006_1_54 B) (ec27162_7006_1_1789 H B K) (ec27162_7006_1_2343 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2387 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) ec27162_7006_1_741 ec27162_7006_1_990 → @Eq.{1} Real ec27162_7006_1_741 ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_948 ec27162_7006_1_990) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K ec27162_7006_1_157 ec27162_7006_1_741 ec27162_7006_1_948 ec27162_7006_1_990 (ec27162_7006_1_2363 B K)

omit g in
theorem ec27162_7006_1_2397 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_232 (ec27162_7006_1_1745 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_232 (ec27162_7006_1_497 B K) (ec27162_7006_1_1745 H B K) (ec27162_7006_1_2374 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2408 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1251 ec27162_7006_1_1163) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_81 H) (ec27162_7006_1_151 H) ec27162_7006_1_1251 ec27162_7006_1_1163 (ec27162_7006_1_2068 A D κ H c B K S (ec27162_7006_1_56 H) ec27162_7006_1_1251 (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_787 (ec27162_7006_1_56 H) (ec27162_7006_1_2031 A D κ H c B K S) (ec27162_7006_1_2173 A D κ H c B K S))) (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_696 (ec27162_7006_1_151 H) (ec27162_7006_1_1986 A D κ H c B K S) (ec27162_7006_1_2205 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2409 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1251 ec27162_7006_1_1163) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2408 A D κ H c B K S (ec27162_7006_1_75 H)

omit g in
theorem ec27162_7006_1_2418 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_150 (ec27162_7006_1_1689 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_150 (ec27162_7006_1_782 H K) (ec27162_7006_1_1689 H B K) (ec27162_7006_1_2397 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2431 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1628 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1576 ec27162_7006_1_1628) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1576 ec27162_7006_1_1628 Bool.false Bool.false (ec27162_7006_1_2409 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2433 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1023 ec27162_7006_1_1357) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2370 B K (ec27162_7006_1_2026 B K ec27162_7006_1_92 ec27162_7006_1_1354 (nat_lit 256) (ec27162_7006_1_2015 B K ec27162_7006_1_885 ec27162_7006_1_92 (ec27162_7006_1_1979 B K) (ec27162_7006_1_2017 B K)))

omit g in
theorem ec27162_7006_1_2434 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1023 ec27162_7006_1_1357) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2433 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit g in
theorem ec27162_7006_1_2441 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_55 (ec27162_7006_1_1466 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2063 A D κ H c B K S ec27162_7006_1_55 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1466 H B K) (ec27162_7006_1_2418 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2448 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 23039)) ec27162_7006_1_1573) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1573 Bool.false (nat_lit 23039) (ec27162_7006_1_2434 B K)

omit g in
theorem ec27162_7006_1_2457 :
    ∀ (B K : Real), @Eq.{1} Real ec27162_7006_1_95 ec27162_7006_1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_993 ec27162_7006_1_1323) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2351 B K (ec27162_7006_1_2015 B K ec27162_7006_1_834 ec27162_7006_1_95 (ec27162_7006_1_1957 B K) (ec27162_7006_1_2163 B K))

omit g in
theorem ec27162_7006_1_2458 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_993 ec27162_7006_1_1323) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2457 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit g in
theorem ec27162_7006_1_2468 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1445 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1445 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60)) (ec27162_7006_1_2441 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2474 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1474 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1596 ec27162_7006_1_1474) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1596 ec27162_7006_1_1474 Bool.false Bool.false (ec27162_7006_1_2448 B K)

omit g in
theorem ec27162_7006_1_2475 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 5898239)) ec27162_7006_1_1524) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1524 Bool.false (nat_lit 5898239) (ec27162_7006_1_2458 B K)

omit g in
theorem ec27162_7006_1_2487 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_1128 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1542 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_915 ec27162_7006_1_1128) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2072 A D κ H c B K S (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_915 ec27162_7006_1_1128 (ec27162_7006_1_2468 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2495 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1676 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1548 ec27162_7006_1_1676) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1548 ec27162_7006_1_1676 Bool.false Bool.false (ec27162_7006_1_2475 B K)

omit g in
theorem ec27162_7006_1_2538 :
    ∀ (B K : Real), @Eq.{1} Real (ec27162_7006_1_1003 B K) (ec27162_7006_1_313 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1183 ec27162_7006_1_1035) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2228 B K (ec27162_7006_1_2308 B K)

omit g in
theorem ec27162_7006_1_2542 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1183 ec27162_7006_1_1035) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2538 B K (ec27162_7006_1_1589 B K)

omit g in
theorem ec27162_7006_1_2569 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1576 ec27162_7006_1_1628) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2431 A D κ H c B K S (ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_78 K) (ec27162_7006_1_175 K) ec27162_7006_1_1322 ec27162_7006_1_1287 (ec27162_7006_1_2068 A D κ H c B K S (ec27162_7006_1_47 K) ec27162_7006_1_1322 (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_864 (ec27162_7006_1_47 K) (ec27162_7006_1_2052 A D κ H c B K S) (ec27162_7006_1_2066 A D κ H c B K S))) (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_825 (ec27162_7006_1_175 K) (ec27162_7006_1_2048 A D κ H c B K S) (ec27162_7006_1_2157 A D κ H c B K S)) (ec27162_7006_1_76 K))

omit g in
theorem ec27162_7006_1_2571 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec27162_7006_1_297 (ec27162_7006_1_6 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_954 ec27162_7006_1_1105) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2368 B K (ec27162_7006_1_2236 B K)

omit g in
theorem ec27162_7006_1_2572 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_954 ec27162_7006_1_1105) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2571 B K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec27162_7006_1_157 K (ec27162_7006_1_532 A D κ H c B K g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit g in
theorem ec27162_7006_1_2590 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_1468) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1468 Bool.false (nat_lit 589823) (ec27162_7006_1_2572 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2601 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1548 ec27162_7006_1_1676) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2495 B K (ec27162_7006_1_2025 B K ec27162_7006_1_1669 Bool.false (nat_lit 589823) (ec27162_7006_1_2021 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_7006_1_92) ec27162_7006_1_90 ec27162_7006_1_1362 ec27162_7006_1_1326 (ec27162_7006_1_2022 B K ec27162_7006_1_92 ec27162_7006_1_1355 (nat_lit 10) (ec27162_7006_1_2013 B K ec27162_7006_1_885 ec27162_7006_1_92 (ec27162_7006_1_1979 B K) (ec27162_7006_1_2017 B K))) (ec27162_7006_1_2015 B K ec27162_7006_1_846 ec27162_7006_1_90 (ec27162_7006_1_1966 B K) (ec27162_7006_1_2149 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

omit g in
theorem ec27162_7006_1_2624 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1798 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1846 ec27162_7006_1_1798) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1846 ec27162_7006_1_1798 Bool.false Bool.false (ec27162_7006_1_2601 B K)

omit g in
theorem ec27162_7006_1_2638 :
    ∀ (B K : Real), @Eq.{1} Real ec27162_7006_1_741 ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_948 ec27162_7006_1_990) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2387 B K (ec27162_7006_1_2329 B K)

omit g in
theorem ec27162_7006_1_2639 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_948 ec27162_7006_1_990) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2638 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27162_7006_1_741 ec27162_7006_1_157 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

omit g in
theorem ec27162_7006_1_2647 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 19583999)) ec27162_7006_1_1415) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1415 Bool.false (nat_lit 19583999) (ec27162_7006_1_2639 B K)

omit g in
theorem ec27162_7006_1_2656 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1542 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_915 ec27162_7006_1_1128) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2487 A D κ H c B K S (ec27162_7006_1_2240 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2731 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1596 ec27162_7006_1_1474) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2474 B K (ec27162_7006_1_2590 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2820 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1846 ec27162_7006_1_1798) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2624 B K (ec27162_7006_1_2731 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2825 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_2012 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1947 ec27162_7006_1_2012) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1947 ec27162_7006_1_2012 Bool.false Bool.true (ec27162_7006_1_2820 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2886 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1459 ec27162_7006_1_1152) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2050 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2887 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1520 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1267 ec27162_7006_1_794) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2214 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2888 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1542 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_915 ec27162_7006_1_1128) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2656 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2893 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1028 ec27162_7006_1_1678) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2299 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2894 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1576 ec27162_7006_1_1628) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2569 A D κ H c B K S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec96553_4398_1_883 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_518 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 (Nat.add ec96553_4398_1_281 ec96553_4398_1_389) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_518 (nat_lit 0) (ec96553_4398_1_88 ec96553_4398_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_4398_1_627) (ec96553_4398_1_631 ec96553_4398_1_3 ec96553_4398_1_518 ec96553_4398_1_232 ec96553_4398_1_630) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_627 ec96553_4398_1_281 ec96553_4398_1_389 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_627 ec96553_4398_1_160 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_4398_1_627 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_4398_1_627) (ec96553_4398_1_628 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_4398_1_792) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_4398_1_627 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec96553_4398_1_83) ec96553_4398_1_518 ec96553_4398_1_155 ec96553_4398_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_627 ec96553_4398_1_83 ec96553_4398_1_104 (nat_lit 10000000000) (ec96553_4398_1_631 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_4398_1_792)) (ec96553_4398_1_628 ec96553_4398_1_3 ec96553_4398_1_518 ec96553_4398_1_232 ec96553_4398_1_630) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_4398_1_518 ec96553_4398_1_83 Bool.false (nat_lit 10000000000) (nat_lit 0) ec96553_4398_1_471)))

theorem ec96553_4398_1_884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_518 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_883 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec96553_4398_1_886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_4398_1_283 g).1 (ec96553_4398_1_884 g)

theorem ec96553_4398_1_887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_394 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec96553_4398_1_394 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g) (ec96553_4398_1_886 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

theorem ec24948_3334_1_901 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 ec24948_3334_1_807 ec24948_3334_1_127 ec24948_3334_1_807 :=
  ec24948_3334_1_188 ec24948_3334_1_807

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


