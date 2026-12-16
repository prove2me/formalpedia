-- Prove2me | Definitions.hex_07.hex_40.Def_OAIQ844VE091
-- name    : OAIQ844VE091
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:25:52.83448+00:00
-- url     : https://prove2.me/theorems/07402e74-4978-5fbe-9758-a3fe867c505a
-- title:
--   Definitions bundle OAIQ844VE091 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 604 declarations of OpenAI's Lean: 213 definitions and 391 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_164` and 173 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AugmentedDiscrepancy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AugmentedDiscrepancy.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Transfer_TupleEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/TupleEncoding.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE021`, `OAIQ844VE058`, `OAIQ844VE060`, `OAIQ844VE061` and `OAIQ844VE065` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE106`, `OAIQ844VE116`, `OAIQ844VE117`, `OAIQ844VE118`, `OAIQ844VE119` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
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
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e3.hex_d3.Def_OAIQ844VE021
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_a6.hex_c5.Def_OAIQ844VE060
import Definitions.hex_f6.hex_60.Def_OAIQ844VE061
import Definitions.hex_38.hex_24.Def_OAIQ844VE065

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AugmentedDiscrepancy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-scale discrepancy on jets

Adjoining short rows to a seed gives a polynomial `V` of low weighted degree
that is nonzero at the target. On jets, the difference between `V` and a
multiple of the larger prescribed factor is a combination of terms of low
weighted degree divisible on jets by a smaller factor.

The additional coordinate indexed by `none` gives the digit base `θ`.
-/

section
noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

/-! ## Sizes and scales -/

variable {B K H : ℝ}

namespace Scale

variable (s : Scale B K H)
include s

/-- Bound residues in terms of `liftBound`. -/
lemma abs_residue {ℓ n : ℕ} (hℓ : 0 < ℓ) {A : ℝ} (hn : n ≤ A) (x : ℤ) :
    |(↑(x % ((ℓ : ℤ) ^ n)) : ℝ)| ≤ exp (A * liftBound K H ℓ) := by
  have hp : 0 < (ℓ : ℤ) ^ n := by positivity
  calc
    _ ≤ (ℓ : ℝ) ^ n := by
      norm_cast
      rw [Nat.cast_pow, abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
      exact (Int.emod_lt_of_pos x hp).le
    _ ≤ exp (n * log ℓ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.le_exp_log _) _
    _ ≤ _ := Real.exp_monotone (mul_le_mul hn
      (le_add_of_nonneg_right (div_nonneg s.Hpos.le s.tower_pos.le))
      (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hn))

end Scale

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN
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

section

abbrev M := Mon S.τ ⌊cut A⌋₊

end

/-! ## Monomial estimates -/

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

section

def decode (x : a.Axis → ℤ) (i : Option a.ι) : ℤ := eval x (a.code i)

end

lemma decode_none (x : a.Axis → ℤ) : a.decode x none = x none := eval_X ..

/-! ## Bounds -/

variable (g : Scale B K H)
include g

lemma size_le (i) : a.size i ≤ B := sizes_le g.Hpos g.Bpos.le (a.small i)

/-- The logarithmic size of the product bounds the sum of the exponent `L`
and the nominal length for `d`. -/
lemma size_L : a.L + K * a.size (some a.d) ≤ K * a.T := by
  have eq := a.value
  push_cast at eq
  have hn : (a.z₀ none : ℝ) ^ a.L * a.z₀ (some a.d) ≠ 0 :=
    abs_pos.mp (eq.symm ▸ Real.exp_pos _)
  have h := congrArg log eq
  rw [Real.log_abs, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_pow, Real.log_exp] at h
  have hL := mul_le_mul_of_nonneg_left
    ((Real.le_log_iff_exp_le a.base_pos).mpr a.base.1) (Nat.cast_nonneg a.L)
  have hk := g.Kpos
  have hh := g.Hpos
  unfold size sizes
  field_simp at hL ⊢
  linear_combination hL + K * h

lemma step (i) : K * a.size i + 1 ≤ K * B + 1 :=
  add_le_add (mul_le_mul_of_nonneg_left (a.size_le g i) g.Kpos.le) le_rfl

omit g in
theorem ec48127_4474_1_145 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_43 B K H a) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_43 B K H a) → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_43 B K H a)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_43 B K H a))))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true K (ec48127_4474_1_43 B K H a)).2.2.2.2.2

omit g in
theorem ec48127_4474_1_252 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_4474_1_207 B K H a) ec48127_4474_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_207 B K H a) ec48127_4474_1_59) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_4474_1_207 B K H a) ec48127_4474_1_59

omit g in
theorem ec48127_4474_1_325 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)

omit g in
theorem ec48127_4474_1_328 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_53 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)

omit g in
theorem ec48127_4474_1_329 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)

omit g in
theorem ec48127_4474_1_334 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_324 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_324 B K H a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4474_1_324 B K H a)

omit g in
theorem ec48127_4474_1_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308

omit g in
theorem ec48127_4474_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308

omit g in
theorem ec48127_4474_1_344 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308

omit g in
theorem ec48127_4474_1_345 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 ec48127_4474_1_73 ec48127_4474_1_308 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308

omit g in
theorem ec48127_4474_1_350 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_347 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_347 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4474_1_347

omit g in
theorem ec48127_4474_1_351 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4474_1_347

omit g in
theorem ec48127_4474_1_352 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_347 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_4474_1_347

omit g in
theorem ec48127_4474_1_368 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) ec48127_4474_1_119 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.mul (Nat.succ n) ec48127_4474_1_119) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_324 B K H a) ec48127_4474_1_119 Bool.true

omit g in
theorem ec48127_4474_1_382 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_68 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)

omit g in
theorem ec48127_4474_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360

omit g in
theorem ec48127_4474_1_384 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 ec48127_4474_1_136 ec48127_4474_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360

omit g in
theorem ec48127_4474_1_387 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) ec48127_4474_1_68 (ec48127_4474_1_365 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)

omit g in
theorem ec48127_4474_1_389 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360

omit g in
theorem ec48127_4474_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360

omit g in
theorem ec48127_4474_1_393 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)

omit g in
theorem ec48127_4474_1_394 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_68 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)

omit g in
theorem ec48127_4474_1_395 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_4474_1_390

omit g in
theorem ec48127_4474_1_396 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4474_1_390

omit g in
theorem ec48127_4474_1_397 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4474_1_390

omit g in
theorem ec48127_4474_1_398 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_388 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_388 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_388 B)

omit g in
theorem ec48127_4474_1_399 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_388 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_388 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_388 B)

omit g in
theorem ec48127_4474_1_400 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) ec48127_4474_1_243 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add ec48127_4474_1_243 l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_324 B K H a) ec48127_4474_1_243

omit g in
theorem ec48127_4474_1_401 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_388 B)

omit g in
theorem ec48127_4474_1_402 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_390 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_4474_1_390

omit g in
theorem ec48127_4474_1_403 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4474_1_390

omit g in
theorem ec48127_4474_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370

omit g in
theorem ec48127_4474_1_406 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 ec48127_4474_1_69 ec48127_4474_1_370 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370

omit g in
theorem ec48127_4474_1_409 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370

omit g in
theorem ec48127_4474_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370

omit g in
theorem ec48127_4474_1_411 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_407 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_4474_1_407

omit g in
theorem ec48127_4474_1_413 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4474_1_407

omit g in
theorem ec48127_4474_1_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_4474_1_407

omit g in
theorem ec48127_4474_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 ec48127_4474_1_48 ec48127_4474_1_378 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378

omit g in
theorem ec48127_4474_1_418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378

omit g in
theorem ec48127_4474_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378

omit g in
theorem ec48127_4474_1_432 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_70 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)

omit g in
theorem ec48127_4474_1_433 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)

omit g in
theorem ec48127_4474_1_434 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)

omit g in
theorem ec48127_4474_1_435 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_70 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)

omit g in
theorem ec48127_4474_1_438 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)

omit g in
theorem ec48127_4474_1_440 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)

omit g in
theorem ec48127_4474_1_441 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_82 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)

omit g in
theorem ec48127_4474_1_442 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_82 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)

omit g in
theorem ec48127_4474_1_444 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_78 d) :=
  fun (B : Real) ↦ ec48127_4474_1_127 (ec48127_4474_1_427 B)

omit g in
theorem ec48127_4474_1_446 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) ec48127_4474_1_78 (ec48127_4474_1_427 B) :=
  fun (B : Real) ↦ ec48127_4474_1_118 (ec48127_4474_1_427 B)

omit g in
theorem ec48127_4474_1_448 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) d t :=
  fun (B : Real) ↦ ec48127_4474_1_124 (ec48127_4474_1_427 B)

omit g in
theorem ec48127_4474_1_449 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_78 d) :=
  fun (B : Real) ↦ ec48127_4474_1_139 (ec48127_4474_1_427 B)

omit g in
theorem ec48127_4474_1_450 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_447 B)

omit g in
theorem ec48127_4474_1_451 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_447 B) (Nat.add k l) Bool.false :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_447 B)

omit g in
theorem ec48127_4474_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_78 d) :=
  ec48127_4474_1_127 ec48127_4474_1_429

omit g in
theorem ec48127_4474_1_453 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_447 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_447 B)

omit g in
theorem ec48127_4474_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_78 d) :=
  ec48127_4474_1_139 ec48127_4474_1_429

omit g in
theorem ec48127_4474_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 ec48127_4474_1_78 ec48127_4474_1_429 :=
  ec48127_4474_1_118 ec48127_4474_1_429

omit g in
theorem ec48127_4474_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 d t :=
  ec48127_4474_1_124 ec48127_4474_1_429

omit g in
theorem ec48127_4474_1_458 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4474_1_454

omit g in
theorem ec48127_4474_1_459 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_454 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4474_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_4474_1_454

omit g in
theorem ec48127_4474_1_468 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) ec48127_4474_1_76 (ec48127_4474_1_460 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)

omit g in
theorem ec48127_4474_1_469 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_76 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)

omit g in
theorem ec48127_4474_1_470 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_76 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)

omit g in
theorem ec48127_4474_1_472 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)

omit g in
theorem ec48127_4474_1_474 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_473 B K)

omit g in
theorem ec48127_4474_1_475 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_473 B K)

omit g in
theorem ec48127_4474_1_477 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_473 B K)

omit g in
theorem ec48127_4474_1_484 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_121 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)

omit g in
theorem ec48127_4474_1_485 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)

omit g in
theorem ec48127_4474_1_486 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) ec48127_4474_1_121 (ec48127_4474_1_464 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)

omit g in
theorem ec48127_4474_1_488 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_121 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)

omit g in
theorem ec48127_4474_1_489 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_487 B K)

omit g in
theorem ec48127_4474_1_490 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_487 B K)

omit g in
theorem ec48127_4474_1_491 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_487 B K)

omit g in
theorem ec48127_4474_1_492 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_487 B K)

omit g in
theorem ec48127_4474_1_494 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_487 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_487 B K)

omit g in
theorem ec48127_4474_1_497 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) ec48127_4474_1_19 ec48127_4474_1_183 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a) ec48127_4474_1_19 (ec48127_4474_1_207 B K H a) ec48127_4474_1_183 (ec48127_4474_1_329 B K H a)

omit g in
theorem ec48127_4474_1_498 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_4474_1_207 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_53 ec48127_4474_1_19) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_325 B K H a ec48127_4474_1_19 (ec48127_4474_1_207 B K H a) ec48127_4474_1_183 (ec48127_4474_1_329 B K H a)

omit g in
theorem ec48127_4474_1_500 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) ec48127_4474_1_59 ec48127_4474_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_473 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4474_1_59) (Nat.mul n ec48127_4474_1_132) :=
  fun (B K : Real) ↦ ec48127_4474_1_475 B K ec48127_4474_1_59 ec48127_4474_1_132

omit g in
theorem ec48127_4474_1_503 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 ec48127_4474_1_46 ec48127_4474_1_251 :=
  ec48127_4474_1_343 ec48127_4474_1_46 ec48127_4474_1_27 ec48127_4474_1_251 ec48127_4474_1_345

omit g in
theorem ec48127_4474_1_515 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)) ec48127_4474_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_53 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_328 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917696)) (ec48127_4474_1_497 B K H a)

omit g in
theorem ec48127_4474_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 ec48127_4474_1_67 ec48127_4474_1_310 :=
  ec48127_4474_1_392 ec48127_4474_1_67 ec48127_4474_1_25 ec48127_4474_1_310 ec48127_4474_1_384

omit g in
theorem ec48127_4474_1_517 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) ec48127_4474_1_52 (ec48127_4474_1_326 B) :=
  fun (B : Real) ↦ ec48127_4474_1_393 B ec48127_4474_1_52 (ec48127_4474_1_6 B) (ec48127_4474_1_326 B) (ec48127_4474_1_387 B)

omit g in
theorem ec48127_4474_1_518 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 ec48127_4474_1_51 ec48127_4474_1_336 :=
  ec48127_4474_1_405 ec48127_4474_1_51 ec48127_4474_1_27 ec48127_4474_1_336 ec48127_4474_1_406

omit g in
theorem ec48127_4474_1_522 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 ec48127_4474_1_4 ec48127_4474_1_157 :=
  ec48127_4474_1_343 ec48127_4474_1_4 ec48127_4474_1_25 ec48127_4474_1_157 ec48127_4474_1_503

omit g in
theorem ec48127_4474_1_523 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 ec48127_4474_1_5 ec48127_4474_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 ec48127_4474_1_5 ec48127_4474_1_330 ec48127_4474_1_180 ec48127_4474_1_416

omit g in
theorem ec48127_4474_1_528 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) (ec48127_4474_1_207 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_82 ec48127_4474_1_44) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_442 B K H a ec48127_4474_1_44 (ec48127_4474_1_207 B K H a) (ec48127_4474_1_355 B K H a) (ec48127_4474_1_434 B K H a)

omit g in
theorem ec48127_4474_1_529 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) ec48127_4474_1_44 (ec48127_4474_1_355 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_440 B K H a ec48127_4474_1_44 (ec48127_4474_1_207 B K H a) (ec48127_4474_1_355 B K H a) (ec48127_4474_1_434 B K H a)

omit g in
theorem ec48127_4474_1_530 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) ec48127_4474_1_47 (ec48127_4474_1_353 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_433 B K H a ec48127_4474_1_47 (ec48127_4474_1_207 B K H a) (ec48127_4474_1_353 B K H a) (ec48127_4474_1_438 B K H a)

omit g in
theorem ec48127_4474_1_532 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) ec48127_4474_1_30 ec48127_4474_1_381 :=
  fun (B : Real) ↦ ec48127_4474_1_448 B ec48127_4474_1_30 (ec48127_4474_1_6 B) ec48127_4474_1_381 (ec48127_4474_1_446 B)

omit g in
theorem ec48127_4474_1_533 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 ec48127_4474_1_30 ec48127_4474_1_381 :=
  ec48127_4474_1_457 ec48127_4474_1_30 ec48127_4474_1_26 ec48127_4474_1_381 ec48127_4474_1_456

omit g in
theorem ec48127_4474_1_534 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add (nat_lit 0) ec48127_4474_1_77) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_334 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_59 (nat_lit 0) ec48127_4474_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4474_1_324 B K H a)) (ec48127_4474_1_515 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_4474_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 ec48127_4474_1_45 ec48127_4474_1_253 :=
  ec48127_4474_1_392 ec48127_4474_1_45 ec48127_4474_1_29 ec48127_4474_1_253 ec48127_4474_1_516

omit g in
theorem ec48127_4474_1_538 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) ec48127_4474_1_22 ec48127_4474_1_152 :=
  fun (B : Real) ↦ ec48127_4474_1_393 B ec48127_4474_1_22 (ec48127_4474_1_250 B) ec48127_4474_1_152 (ec48127_4474_1_517 B)

omit g in
theorem ec48127_4474_1_539 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) ec48127_4474_1_33 (ec48127_4474_1_354 B K) :=
  fun (B K : Real) ↦ ec48127_4474_1_472 B K ec48127_4474_1_33 (ec48127_4474_1_289 B K) (ec48127_4474_1_354 B K) (ec48127_4474_1_468 B K)

omit g in
theorem ec48127_4474_1_540 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 ec48127_4474_1_2 ec48127_4474_1_179 :=
  ec48127_4474_1_405 ec48127_4474_1_2 ec48127_4474_1_258 ec48127_4474_1_179 ec48127_4474_1_518

omit g in
theorem ec48127_4474_1_543 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) ec48127_4474_1_75 (ec48127_4474_1_437 B K) :=
  fun (B K : Real) ↦ ec48127_4474_1_485 B K ec48127_4474_1_75 (ec48127_4474_1_8 K) (ec48127_4474_1_437 B K) (ec48127_4474_1_486 B K)

omit g in
theorem ec48127_4474_1_547 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 ec48127_4474_1_24 ec48127_4474_1_153 :=
  ec48127_4474_1_392 ec48127_4474_1_24 ec48127_4474_1_26 ec48127_4474_1_153 ec48127_4474_1_535

omit g in
theorem ec48127_4474_1_549 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) ec48127_4474_1_1 ec48127_4474_1_161 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_433 B K H a ec48127_4474_1_1 (ec48127_4474_1_279 B K H a) ec48127_4474_1_161 (ec48127_4474_1_530 B K H a)

omit g in
theorem ec48127_4474_1_550 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) ec48127_4474_1_9 ec48127_4474_1_165 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_440 B K H a ec48127_4474_1_9 (ec48127_4474_1_279 B K H a) ec48127_4474_1_165 (ec48127_4474_1_529 B K H a)

omit g in
theorem ec48127_4474_1_554 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 (ec48127_4474_1_427 B) ec48127_4474_1_0 ec48127_4474_1_172 :=
  fun (B : Real) ↦ ec48127_4474_1_448 B ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 (ec48127_4474_1_532 B)

omit g in
theorem ec48127_4474_1_555 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 ec48127_4474_1_429 ec48127_4474_1_0 ec48127_4474_1_172 :=
  ec48127_4474_1_457 ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 ec48127_4474_1_533

omit g in
theorem ec48127_4474_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_4474_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_136 (nat_lit 1)) :=
  ec48127_4474_1_389 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec48127_4474_1_547

omit g in
theorem ec48127_4474_1_559 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) ec48127_4474_1_15 ec48127_4474_1_148 :=
  fun (B K : Real) ↦ ec48127_4474_1_472 B K ec48127_4474_1_15 (ec48127_4474_1_278 B K) ec48127_4474_1_148 (ec48127_4474_1_539 B K)

omit g in
theorem ec48127_4474_1_561 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) ec48127_4474_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_70 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_435 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917704)) (ec48127_4474_1_549 B K H a)

omit g in
theorem ec48127_4474_1_563 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) ec48127_4474_1_31 (ec48127_4474_1_361 B K) :=
  fun (B K : Real) ↦ ec48127_4474_1_485 B K ec48127_4474_1_31 (ec48127_4474_1_250 B) (ec48127_4474_1_361 B K) (ec48127_4474_1_543 B K)

omit g in
theorem ec48127_4474_1_564 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_293 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)

omit g in
theorem ec48127_4474_1_565 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)

omit g in
theorem ec48127_4474_1_566 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_293 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)

omit g in
theorem ec48127_4474_1_568 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)

omit g in
theorem ec48127_4474_1_569 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_570 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_571 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_572 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_573 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_574 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_575 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_576 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_577 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_567 B K H a)

omit g in
theorem ec48127_4474_1_579 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)) ec48127_4474_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_76 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4474_1_469 B K (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1687945472)) (ec48127_4474_1_559 B K)

omit g in
theorem ec48127_4474_1_581 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) ec48127_4474_1_23 ec48127_4474_1_173 :=
  fun (B K : Real) ↦ ec48127_4474_1_485 B K ec48127_4474_1_23 (ec48127_4474_1_289 B K) ec48127_4474_1_173 (ec48127_4474_1_563 B K)

omit g in
theorem ec48127_4474_1_584 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_283 (ec48127_4474_1_560 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_283 ec48127_4474_1_27 (ec48127_4474_1_560 B K H a) (ec48127_4474_1_565 B K H a)

omit g in
theorem ec48127_4474_1_585 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_330 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378 (Nat.add ec48127_4474_1_185 ec48127_4474_1_245) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_330 (nat_lit 0) (ec48127_4474_1_63 ec48127_4474_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_4474_1_419) (ec48127_4474_1_420 ec48127_4474_1_5 ec48127_4474_1_330 ec48127_4474_1_180 ec48127_4474_1_416) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4474_1_419 ec48127_4474_1_185 ec48127_4474_1_245 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4474_1_419 ec48127_4474_1_128 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_4474_1_419 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_59 (nat_lit 0) ec48127_4474_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_4474_1_419) (ec48127_4474_1_418 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_4474_1_523) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_4474_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_4474_1_59) ec48127_4474_1_330 ec48127_4474_1_109 ec48127_4474_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4474_1_419 ec48127_4474_1_59 ec48127_4474_1_74 (nat_lit 10000000000) (ec48127_4474_1_420 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_4474_1_523)) (ec48127_4474_1_418 ec48127_4474_1_5 ec48127_4474_1_330 ec48127_4474_1_180 ec48127_4474_1_416) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_4474_1_330 ec48127_4474_1_59 Bool.false (nat_lit 10000000000) (nat_lit 0) ec48127_4474_1_294)))

omit g in
theorem ec48127_4474_1_586 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48127_4474_1_330) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48127_4474_1_330 B (ec48127_4474_1_49 B K H g) ec48127_4474_1_585

omit g in
theorem ec48127_4474_1_587 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_4474_1_256 B K).1 ((ec48127_4474_1_184 B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_330 B ec48127_4474_1_585 (ec48127_4474_1_49 B K H g))) (ec48127_4474_1_226 B K H g)

omit g in
theorem ec48127_4474_1_588 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_240 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_4474_1_256 B K).2.2.2.2.2.2.2.2.2.2.1 (ec48127_4474_1_587 B K H g)

omit g in
theorem ec48127_4474_1_589 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_278 B K) (ec48127_4474_1_587 B K H g)

omit g in
theorem ec48127_4474_1_590 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_276 (ec48127_4474_1_556 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_276 ec48127_4474_1_25 (ec48127_4474_1_556 B K H a) (ec48127_4474_1_584 B K H a)

omit g in
theorem ec48127_4474_1_591 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_262 (ec48127_4474_1_551 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_262 ec48127_4474_1_29 (ec48127_4474_1_551 B K H a) (ec48127_4474_1_590 B K H a)

omit g in
theorem ec48127_4474_1_592 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_255 (ec48127_4474_1_546 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_255 ec48127_4474_1_26 (ec48127_4474_1_546 B K H a) (ec48127_4474_1_591 B K H a)

omit g in
theorem ec48127_4474_1_593 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_247 (ec48127_4474_1_537 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_247 (ec48127_4474_1_291 B K H a) (ec48127_4474_1_537 B K H a) (ec48127_4474_1_592 B K H a)

omit g in
theorem ec48127_4474_1_594 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_239 (ec48127_4474_1_524 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_239 ec48127_4474_1_337 (ec48127_4474_1_524 B K H a) (ec48127_4474_1_593 B K H a)

omit g in
theorem ec48127_4474_1_595 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_227 (ec48127_4474_1_519 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_227 (ec48127_4474_1_80 B K H a) (ec48127_4474_1_519 B K H a) (ec48127_4474_1_594 B K H a)

omit g in
theorem ec48127_4474_1_596 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_193 (ec48127_4474_1_512 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_193 (ec48127_4474_1_224 B K H a) (ec48127_4474_1_512 B K) (ec48127_4474_1_595 B K H a)

omit g in
theorem ec48127_4474_1_597 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_149 (ec48127_4474_1_507 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_149 (ec48127_4474_1_6 B) (ec48127_4474_1_507 B K) (ec48127_4474_1_596 B K H a)

omit g in
theorem ec48127_4474_1_598 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)) (ec48127_4474_1_6 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_293 ec48127_4474_1_149) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_566 B K H a ec48127_4474_1_149 (ec48127_4474_1_6 B) (ec48127_4474_1_507 B K) (ec48127_4474_1_596 B K H a)

omit g in
theorem ec48127_4474_1_599 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_126 (ec48127_4474_1_499 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_126 (ec48127_4474_1_8 K) (ec48127_4474_1_499 B K) (ec48127_4474_1_597 B K H a)

omit g in
theorem ec48127_4474_1_600 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_81 (ec48127_4474_1_443 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_81 (ec48127_4474_1_250 B) (ec48127_4474_1_443 B K) (ec48127_4474_1_599 B K H a)

omit g in
theorem ec48127_4474_1_601 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_36 ec48127_4474_1_333 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_36 (ec48127_4474_1_289 B K) ec48127_4474_1_333 (ec48127_4474_1_600 B K H a)

omit g in
theorem ec48127_4474_1_602 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_4474_1_258) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_293 ec48127_4474_1_10) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_564 B K H a ec48127_4474_1_10 ec48127_4474_1_258 ec48127_4474_1_155 (ec48127_4474_1_601 B K H a)

omit g in
theorem ec48127_4474_1_603 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) ec48127_4474_1_10 ec48127_4474_1_155 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_568 B K H a ec48127_4474_1_10 ec48127_4474_1_258 ec48127_4474_1_155 (ec48127_4474_1_601 B K H a)

omit g in
theorem ec48127_4474_1_604 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)) ec48127_4474_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_293 ec48127_4474_1_10) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_566 B K H a ec48127_4474_1_10 ec48127_4474_1_258 ec48127_4474_1_155 (ec48127_4474_1_601 B K H a)

omit g in
theorem ec48127_4474_1_605 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) ec48127_4474_1_64 ec48127_4474_1_415 → @LE.le.{0} Real Real.instLE ec48127_4474_1_266 ec48127_4474_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_323 ec48127_4474_1_415) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_574 B K H a ec48127_4474_1_266 ec48127_4474_1_64 ec48127_4474_1_323 ec48127_4474_1_415 (ec48127_4474_1_576 B K H a ec48127_4474_1_258 ec48127_4474_1_313 (nat_lit 594) (ec48127_4474_1_602 B K H a))

omit g in
theorem ec48127_4474_1_606 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add (nat_lit 0) ec48127_4474_1_309) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_570 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_59 (nat_lit 0) ec48127_4474_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4474_1_567 B K H a)) (ec48127_4474_1_566 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47824)) (ec48127_4474_1_603 B K H a))

omit g in
theorem ec48127_4474_1_607 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add (nat_lit 0) ec48127_4474_1_309) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_606 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_4474_1_608 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_4474_1_454 (Nat.add ec48127_4474_1_285 ec48127_4474_1_290) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4474_1_454 ec48127_4474_1_285 ec48127_4474_1_290 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_4474_1_454 ec48127_4474_1_106 ec48127_4474_1_54 ec48127_4474_1_181 ec48127_4474_1_229 (ec48127_4474_1_458 ec48127_4474_1_59 ec48127_4474_1_112 (nat_lit 2125) (ec48127_4474_1_455 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec48127_4474_1_555)) (ec48127_4474_1_459 ec48127_4474_1_26 ec48127_4474_1_211 (nat_lit 64) (ec48127_4474_1_452 ec48127_4474_1_30 ec48127_4474_1_26 ec48127_4474_1_381 ec48127_4474_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360 (Nat.add ec48127_4474_1_303 ec48127_4474_1_471) ec48127_4474_1_106 ec48127_4474_1_54 (Nat.mul (nat_lit 2125) ec48127_4474_1_158) (Nat.mul (nat_lit 64) ec48127_4474_1_215) (ec48127_4474_1_395 ec48127_4474_1_59 ec48127_4474_1_158 (nat_lit 2125) (ec48127_4474_1_383 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec48127_4474_1_547)) (ec48127_4474_1_403 ec48127_4474_1_26 ec48127_4474_1_215 (nat_lit 64) (ec48127_4474_1_389 ec48127_4474_1_24 ec48127_4474_1_26 ec48127_4474_1_153 ec48127_4474_1_535)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_4474_1_397 ec48127_4474_1_303 ec48127_4474_1_471 Bool.false Bool.false (ec48127_4474_1_396 ec48127_4474_1_281 Bool.false (nat_lit 639) (ec48127_4474_1_402 ec48127_4474_1_59 ec48127_4474_1_29 ec48127_4474_1_160 ec48127_4474_1_220 ec48127_4474_1_558 (ec48127_4474_1_383 ec48127_4474_1_45 ec48127_4474_1_29 ec48127_4474_1_253 ec48127_4474_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48127_4474_1_59 ec48127_4474_1_258 ec48127_4474_1_29 ec48127_4474_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_4474_1_29 ec48127_4474_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec48127_4474_1_397 ec48127_4474_1_312 ec48127_4474_1_377 Bool.false Bool.false (ec48127_4474_1_402 ec48127_4474_1_96 ec48127_4474_1_56 ec48127_4474_1_214 ec48127_4474_1_241 (ec48127_4474_1_403 ec48127_4474_1_59 ec48127_4474_1_160 (nat_lit 1485) ec48127_4474_1_558) (ec48127_4474_1_395 ec48127_4474_1_25 ec48127_4474_1_233 (nat_lit 64) (ec48127_4474_1_383 ec48127_4474_1_67 ec48127_4474_1_25 ec48127_4474_1_310 ec48127_4474_1_384)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308 (Nat.add ec48127_4474_1_301 ec48127_4474_1_299) ec48127_4474_1_96 ec48127_4474_1_56 (Nat.mul (nat_lit 1485) ec48127_4474_1_117) (Nat.mul (nat_lit 64) ec48127_4474_1_178) (ec48127_4474_1_352 ec48127_4474_1_59 ec48127_4474_1_117 (nat_lit 1485) (ec48127_4474_1_344 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec48127_4474_1_522)) (ec48127_4474_1_351 ec48127_4474_1_25 ec48127_4474_1_178 (nat_lit 64) (ec48127_4474_1_342 ec48127_4474_1_4 ec48127_4474_1_25 ec48127_4474_1_157 ec48127_4474_1_503)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4474_1_347 ec48127_4474_1_301 ec48127_4474_1_299 Bool.false Bool.false (ec48127_4474_1_350 ec48127_4474_1_287 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_4474_1_347 ec48127_4474_1_93 ec48127_4474_1_61 ec48127_4474_1_174 ec48127_4474_1_217 (ec48127_4474_1_351 ec48127_4474_1_59 ec48127_4474_1_111 (nat_lit 297) (ec48127_4474_1_342 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec48127_4474_1_522)) (ec48127_4474_1_352 ec48127_4474_1_27 ec48127_4474_1_209 (nat_lit 128) (ec48127_4474_1_344 ec48127_4474_1_46 ec48127_4474_1_27 ec48127_4474_1_251 ec48127_4474_1_345)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370 (Nat.add ec48127_4474_1_271 ec48127_4474_1_296) ec48127_4474_1_93 ec48127_4474_1_61 (Nat.mul (nat_lit 297) ec48127_4474_1_110) (Nat.mul (nat_lit 128) ec48127_4474_1_198) (ec48127_4474_1_414 ec48127_4474_1_59 ec48127_4474_1_110 (nat_lit 297) (ec48127_4474_1_409 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec48127_4474_1_540)) (ec48127_4474_1_413 ec48127_4474_1_27 ec48127_4474_1_198 (nat_lit 128) (ec48127_4474_1_410 ec48127_4474_1_51 ec48127_4474_1_27 ec48127_4474_1_336 ec48127_4474_1_406)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4474_1_407 ec48127_4474_1_271 ec48127_4474_1_296 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4474_1_407 ec48127_4474_1_254 Bool.false (nat_lit 593) (ec48127_4474_1_411 ec48127_4474_1_59 ec48127_4474_1_258 ec48127_4474_1_123 ec48127_4474_1_169 (ec48127_4474_1_410 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec48127_4474_1_540) (ec48127_4474_1_409 ec48127_4474_1_2 ec48127_4474_1_258 ec48127_4474_1_179 ec48127_4474_1_518) ec48127_4474_1_421)) (ec48127_4474_1_411 ec48127_4474_1_266 ec48127_4474_1_64 ec48127_4474_1_206 ec48127_4474_1_222 (ec48127_4474_1_413 ec48127_4474_1_258 ec48127_4474_1_175 (nat_lit 594) (ec48127_4474_1_410 ec48127_4474_1_2 ec48127_4474_1_258 ec48127_4474_1_179 ec48127_4474_1_518)) (ec48127_4474_1_414 ec48127_4474_1_27 ec48127_4474_1_199 (nat_lit 256) (ec48127_4474_1_409 ec48127_4474_1_51 ec48127_4474_1_27 ec48127_4474_1_336 ec48127_4474_1_406)) ec48127_4474_1_192))))) (ec48127_4474_1_350 ec48127_4474_1_284 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_4474_1_347 ec48127_4474_1_58 ec48127_4474_1_25 ec48127_4474_1_218 ec48127_4474_1_182 (ec48127_4474_1_351 ec48127_4474_1_27 ec48127_4474_1_196 (nat_lit 10) (ec48127_4474_1_342 ec48127_4474_1_46 ec48127_4474_1_27 ec48127_4474_1_251 ec48127_4474_1_345)) (ec48127_4474_1_344 ec48127_4474_1_4 ec48127_4474_1_25 ec48127_4474_1_157 ec48127_4474_1_503) ec48127_4474_1_94))))) (ec48127_4474_1_396 ec48127_4474_1_373 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_4474_1_390 ec48127_4474_1_162 ec48127_4474_1_26 ec48127_4474_1_319 ec48127_4474_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec48127_4474_1_390 ec48127_4474_1_55 ec48127_4474_1_25 ec48127_4474_1_235 ec48127_4474_1_234 (ec48127_4474_1_403 ec48127_4474_1_29 ec48127_4474_1_231 (nat_lit 10) (ec48127_4474_1_389 ec48127_4474_1_45 ec48127_4474_1_29 ec48127_4474_1_253 ec48127_4474_1_516)) (ec48127_4474_1_389 ec48127_4474_1_67 ec48127_4474_1_25 ec48127_4474_1_310 ec48127_4474_1_384)) (ec48127_4474_1_383 ec48127_4474_1_24 ec48127_4474_1_26 ec48127_4474_1_153 ec48127_4474_1_535) ec48127_4474_1_189)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4474_1_454 ec48127_4474_1_274 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_4474_1_454 ec48127_4474_1_26 ec48127_4474_1_337 ec48127_4474_1_203 ec48127_4474_1_171 (ec48127_4474_1_455 ec48127_4474_1_30 ec48127_4474_1_26 ec48127_4474_1_381 ec48127_4474_1_456) (ec48127_4474_1_452 ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 ec48127_4474_1_533) ec48127_4474_1_431))

omit g in
theorem ec48127_4474_1_609 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec48127_4474_1_26 ec48127_4474_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_504 ec48127_4474_1_376) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_571 B K H a ec48127_4474_1_162 ec48127_4474_1_26 ec48127_4474_1_504 ec48127_4474_1_376 (ec48127_4474_1_573 B K H a ec48127_4474_1_55 ec48127_4474_1_25 ec48127_4474_1_386 ec48127_4474_1_391 (ec48127_4474_1_576 B K H a ec48127_4474_1_29 ec48127_4474_1_379 (nat_lit 10) (ec48127_4474_1_564 B K H a ec48127_4474_1_262 ec48127_4474_1_29 (ec48127_4474_1_551 B K H a) (ec48127_4474_1_590 B K H a))) (ec48127_4474_1_564 B K H a ec48127_4474_1_276 ec48127_4474_1_25 (ec48127_4474_1_556 B K H a) (ec48127_4474_1_584 B K H a))) (ec48127_4474_1_566 B K H a ec48127_4474_1_255 ec48127_4474_1_26 (ec48127_4474_1_546 B K H a) (ec48127_4474_1_591 B K H a))

omit g in
theorem ec48127_4474_1_610 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_504 ec48127_4474_1_376) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_609 B K H a ec48127_4474_1_189

omit g in
theorem ec48127_4474_1_611 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 4185)) ec48127_4474_1_314) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_314 Bool.true (nat_lit 4185) (ec48127_4474_1_607 B K H a)

omit g in
theorem ec48127_4474_1_612 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec48127_4474_1_520) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_520 Bool.false (nat_lit 127) (ec48127_4474_1_610 B K H a)

omit g in
theorem ec48127_4474_1_613 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_327 ec48127_4474_1_430) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_327 ec48127_4474_1_430 Bool.true Bool.false (ec48127_4474_1_611 B K H a)

omit g in
theorem ec48127_4474_1_614 :
    @LE.le.{0} Real Real.instLE ec48127_4474_1_106 ec48127_4474_1_346 :=
  ec48127_4474_1_133 ec48127_4474_1_429 (Nat.add ec48127_4474_1_285 ec48127_4474_1_290) ec48127_4474_1_106 ec48127_4474_1_346 ec48127_4474_1_150 (Nat.mul (nat_lit 64) ec48127_4474_1_147) (ec48127_4474_1_459 ec48127_4474_1_59 ec48127_4474_1_122 (nat_lit 2125) (ec48127_4474_1_452 (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec48127_4474_1_555)) (ec48127_4474_1_458 ec48127_4474_1_337 ec48127_4474_1_147 (nat_lit 64) (ec48127_4474_1_455 ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 ec48127_4474_1_533)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec48127_4474_1_608

omit g in
theorem ec48127_4474_1_615 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_482 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_521 ec48127_4474_1_482) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_521 ec48127_4474_1_482 Bool.false Bool.false (ec48127_4474_1_612 B K H a)

omit g in
theorem ec48127_4474_1_616 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE ec48127_4474_1_266 ec48127_4474_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_323 ec48127_4474_1_415) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_605 B K H a (ec48127_4474_1_577 B K H a ec48127_4474_1_27 ec48127_4474_1_404 (nat_lit 256) (ec48127_4474_1_566 B K H a ec48127_4474_1_283 ec48127_4474_1_27 (ec48127_4474_1_560 B K H a) (ec48127_4474_1_565 B K H a)))

omit g in
theorem ec48127_4474_1_617 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_323 ec48127_4474_1_415) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_616 B K H a ec48127_4474_1_192

omit g in
theorem ec48127_4474_1_618 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 4)) ec48127_4474_1_493) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_493 Bool.false (nat_lit 4) (ec48127_4474_1_617 B K H a)

omit g in
theorem ec48127_4474_1_619 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec48127_4474_1_29 ec48127_4474_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_313 ec48127_4474_1_380) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_571 B K H a ec48127_4474_1_258 ec48127_4474_1_29 ec48127_4474_1_313 ec48127_4474_1_380 (ec48127_4474_1_602 B K H a) (ec48127_4474_1_566 B K H a ec48127_4474_1_262 ec48127_4474_1_29 (ec48127_4474_1_551 B K H a) (ec48127_4474_1_590 B K H a))

omit g in
theorem ec48127_4474_1_620 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_313 ec48127_4474_1_380) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_619 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit g in
theorem ec48127_4474_1_621 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE ec48127_4474_1_337 (ec48127_4474_1_6 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_367 ec48127_4474_1_349) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_574 B K H a ec48127_4474_1_337 (ec48127_4474_1_6 B) ec48127_4474_1_367 ec48127_4474_1_349 (ec48127_4474_1_564 B K H a ec48127_4474_1_239 ec48127_4474_1_337 (ec48127_4474_1_524 B K H a) (ec48127_4474_1_593 B K H a)) (ec48127_4474_1_598 B K H a)

omit g in
theorem ec48127_4474_1_622 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_447 B) (Nat.add ec48127_4474_1_181 ec48127_4474_1_204) Bool.false :=
  fun (B : Real) ↦ ec48127_4474_1_451 B ec48127_4474_1_106 ec48127_4474_1_346 ec48127_4474_1_181 ec48127_4474_1_204 (ec48127_4474_1_453 B ec48127_4474_1_59 ec48127_4474_1_112 (nat_lit 2125) (ec48127_4474_1_449 B (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec48127_4474_1_554 B))) (ec48127_4474_1_450 B ec48127_4474_1_337 ec48127_4474_1_171 (nat_lit 64) (ec48127_4474_1_444 B ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 (ec48127_4474_1_532 B))) ec48127_4474_1_614

omit g in
theorem ec48127_4474_1_623 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_447 B) ec48127_4474_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_447 B) (Nat.add ec48127_4474_1_275 ec48127_4474_1_292) (Bool.or Bool.false Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_447 B) ec48127_4474_1_275 ec48127_4474_1_292 Bool.false Bool.false (ec48127_4474_1_622 B)

omit g in
theorem ec48127_4474_1_624 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 1279)) ec48127_4474_1_478) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_478 Bool.false (nat_lit 1279) (ec48127_4474_1_620 B K H a)

omit g in
theorem ec48127_4474_1_625 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_495 ec48127_4474_1_483) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_495 ec48127_4474_1_483 Bool.false Bool.false (ec48127_4474_1_618 B K H a)

omit g in
theorem ec48127_4474_1_626 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec48127_4474_1_80 B K H a) (ec48127_4474_1_6 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_362 ec48127_4474_1_349) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_574 B K H a (ec48127_4474_1_80 B K H a) (ec48127_4474_1_6 B) ec48127_4474_1_362 ec48127_4474_1_349 (ec48127_4474_1_564 B K H a ec48127_4474_1_227 (ec48127_4474_1_80 B K H a) (ec48127_4474_1_519 B K H a) (ec48127_4474_1_594 B K H a)) (ec48127_4474_1_598 B K H a)

omit g in
theorem ec48127_4474_1_627 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (ec48127_4474_1_289 B K) (ec48127_4474_1_291 B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_317 ec48127_4474_1_371) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_570 B K H a (ec48127_4474_1_289 B K) (ec48127_4474_1_291 B K H a) ec48127_4474_1_317 ec48127_4474_1_371 (ec48127_4474_1_564 B K H a ec48127_4474_1_36 (ec48127_4474_1_289 B K) ec48127_4474_1_333 (ec48127_4474_1_600 B K H a)) (ec48127_4474_1_566 B K H a ec48127_4474_1_247 (ec48127_4474_1_291 B K H a) (ec48127_4474_1_537 B K H a) (ec48127_4474_1_592 B K H a))

omit g in
theorem ec48127_4474_1_628 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_8 K) (ec48127_4474_1_80 B K H a)) (Nat.add ec48127_4474_1_340 ec48127_4474_1_364) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_569 B K H a (ec48127_4474_1_8 K) (ec48127_4474_1_80 B K H a) ec48127_4474_1_340 ec48127_4474_1_364 (ec48127_4474_1_566 B K H a ec48127_4474_1_126 (ec48127_4474_1_8 K) (ec48127_4474_1_499 B K) (ec48127_4474_1_597 B K H a)) (ec48127_4474_1_566 B K H a ec48127_4474_1_227 (ec48127_4474_1_80 B K H a) (ec48127_4474_1_519 B K H a) (ec48127_4474_1_594 B K H a))

omit g in
theorem ec48127_4474_1_629 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_367 ec48127_4474_1_349) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_621 B K H a (ec48127_4474_1_586 B K H g)

omit g in
theorem ec48127_4474_1_630 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 127)) ec48127_4474_1_480) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_480 Bool.false (nat_lit 127) (ec48127_4474_1_629 B K H a g)

omit g in
theorem ec48127_4474_1_631 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_447 B) (Nat.add ec48127_4474_1_275 ec48127_4474_1_292) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_623 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4474_1_447 B) ec48127_4474_1_277 Bool.false (nat_lit 63) (ec48127_4474_1_451 B ec48127_4474_1_337 (ec48127_4474_1_6 B) ec48127_4474_1_147 ec48127_4474_1_211 (ec48127_4474_1_449 B ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172 (ec48127_4474_1_532 B)) (ec48127_4474_1_444 B ec48127_4474_1_30 (ec48127_4474_1_6 B) ec48127_4474_1_381 (ec48127_4474_1_446 B)) (ec48127_4474_1_586 B K H g)))

omit g in
theorem ec48127_4474_1_632 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_4474_1_250 B) (ec48127_4474_1_39 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_359 ec48127_4474_1_331) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_571 B K H a (ec48127_4474_1_39 B) (ec48127_4474_1_250 B) ec48127_4474_1_359 ec48127_4474_1_331 (ec48127_4474_1_576 B K H a (ec48127_4474_1_6 B) ec48127_4474_1_348 (nat_lit 3) (ec48127_4474_1_564 B K H a ec48127_4474_1_149 (ec48127_4474_1_6 B) (ec48127_4474_1_507 B K) (ec48127_4474_1_596 B K H a))) (ec48127_4474_1_566 B K H a ec48127_4474_1_81 (ec48127_4474_1_250 B) (ec48127_4474_1_443 B K) (ec48127_4474_1_599 B K H a))

omit g in
theorem ec48127_4474_1_633 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_359 ec48127_4474_1_331) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_632 B K H a (ec48127_4474_1_191 B)

omit g in
theorem ec48127_4474_1_634 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_250 B) (ec48127_4474_1_8 K))) (Nat.add ec48127_4474_1_335 ec48127_4474_1_341) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_573 B K H a (ec48127_4474_1_250 B) (ec48127_4474_1_8 K) ec48127_4474_1_335 ec48127_4474_1_341 (ec48127_4474_1_564 B K H a ec48127_4474_1_81 (ec48127_4474_1_250 B) (ec48127_4474_1_443 B K) (ec48127_4474_1_599 B K H a)) (ec48127_4474_1_564 B K H a ec48127_4474_1_126 (ec48127_4474_1_8 K) (ec48127_4474_1_499 B K) (ec48127_4474_1_597 B K H a))

omit g in
theorem ec48127_4474_1_635 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_4474_1_106 (ec48127_4474_1_37 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_133 (ec48127_4474_1_427 B) (Nat.add ec48127_4474_1_275 ec48127_4474_1_292) ec48127_4474_1_106 (ec48127_4474_1_37 B) ec48127_4474_1_150 (Nat.mul (nat_lit 64) ec48127_4474_1_203) (ec48127_4474_1_450 B ec48127_4474_1_59 ec48127_4474_1_122 (nat_lit 2125) (ec48127_4474_1_444 B (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec48127_4474_1_554 B))) (ec48127_4474_1_453 B (ec48127_4474_1_6 B) ec48127_4474_1_203 (nat_lit 64) (ec48127_4474_1_449 B ec48127_4474_1_30 (ec48127_4474_1_6 B) ec48127_4474_1_381 (ec48127_4474_1_446 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_4474_1_631 B K H g)

omit g in
theorem ec48127_4474_1_636 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_224 B K H a) ec48127_4474_1_267) (Nat.add ec48127_4474_1_358 ec48127_4474_1_318) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_569 B K H a (ec48127_4474_1_224 B K H a) ec48127_4474_1_267 ec48127_4474_1_358 ec48127_4474_1_318 (ec48127_4474_1_566 B K H a ec48127_4474_1_193 (ec48127_4474_1_224 B K H a) (ec48127_4474_1_512 B K) (ec48127_4474_1_595 B K H a)) (ec48127_4474_1_577 B K H a ec48127_4474_1_258 ec48127_4474_1_315 (nat_lit 1) (ec48127_4474_1_604 B K H a))

omit g in
theorem ec48127_4474_1_637 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 63)) ec48127_4474_1_463) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_463 Bool.false (nat_lit 63) (ec48127_4474_1_633 B K H a)

omit g in
theorem ec48127_4474_1_638 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4474_1_567 B K H a) (ec48127_4474_1_289 B K) ec48127_4474_1_322 → @Eq.{1} Real (ec48127_4474_1_289 B K) (ec48127_4474_1_270 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_461 ec48127_4474_1_322) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_571 B K H a (ec48127_4474_1_270 B K) (ec48127_4474_1_289 B K) ec48127_4474_1_461 ec48127_4474_1_322 (ec48127_4474_1_634 B K H a)

omit g in
theorem ec48127_4474_1_639 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) (Nat.add ec48127_4474_1_164 ec48127_4474_1_228) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_388 B) ec48127_4474_1_106 (ec48127_4474_1_37 B) ec48127_4474_1_164 ec48127_4474_1_228 (ec48127_4474_1_398 B ec48127_4474_1_59 ec48127_4474_1_130 (nat_lit 2125) (ec48127_4474_1_394 B (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26524)) (ec48127_4474_1_538 B))) (ec48127_4474_1_399 B (ec48127_4474_1_6 B) ec48127_4474_1_213 (nat_lit 64) (ec48127_4474_1_382 B ec48127_4474_1_52 (ec48127_4474_1_6 B) (ec48127_4474_1_326 B) (ec48127_4474_1_387 B))) (ec48127_4474_1_635 B K H g)

omit g in
theorem ec48127_4474_1_640 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) (Nat.mul (Nat.succ (nat_lit 2)) ec48127_4474_1_286) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_401 B ec48127_4474_1_286 Bool.false (nat_lit 2) (ec48127_4474_1_639 B K H g)

omit g in
theorem ec48127_4474_1_641 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) ec48127_4474_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) (Nat.add ec48127_4474_1_300 ec48127_4474_1_297) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_388 B) ec48127_4474_1_300 ec48127_4474_1_297 Bool.false Bool.false (ec48127_4474_1_640 B K H g)

omit g in
theorem ec48127_4474_1_642 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_465 ec48127_4474_1_501) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_465 ec48127_4474_1_501 Bool.false Bool.false (ec48127_4474_1_637 B K H a)

omit g in
theorem ec48127_4474_1_643 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_388 B) (Nat.add ec48127_4474_1_300 ec48127_4474_1_297) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_641 B K H g (ec48127_4474_1_401 B ec48127_4474_1_282 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_4474_1_388 B) (ec48127_4474_1_39 B) (ec48127_4474_1_250 B) ec48127_4474_1_219 ec48127_4474_1_176 (ec48127_4474_1_398 B (ec48127_4474_1_6 B) ec48127_4474_1_212 (nat_lit 3) (ec48127_4474_1_394 B ec48127_4474_1_52 (ec48127_4474_1_6 B) (ec48127_4474_1_326 B) (ec48127_4474_1_387 B))) (ec48127_4474_1_382 B ec48127_4474_1_22 (ec48127_4474_1_250 B) ec48127_4474_1_152 (ec48127_4474_1_517 B)) (ec48127_4474_1_191 B)))

omit g in
theorem ec48127_4474_1_644 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_4474_1_89 (ec48127_4474_1_260 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B) (Nat.add ec48127_4474_1_300 ec48127_4474_1_297) ec48127_4474_1_89 (ec48127_4474_1_260 B) (Nat.mul (nat_lit 6375) ec48127_4474_1_134) (Nat.mul (nat_lit 64) ec48127_4474_1_177) (ec48127_4474_1_399 B ec48127_4474_1_59 ec48127_4474_1_134 (nat_lit 6375) (ec48127_4474_1_382 B (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26524)) (ec48127_4474_1_538 B))) (ec48127_4474_1_398 B (ec48127_4474_1_250 B) ec48127_4474_1_177 (nat_lit 64) (ec48127_4474_1_394 B ec48127_4474_1_22 (ec48127_4474_1_250 B) ec48127_4474_1_152 (ec48127_4474_1_517 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_4474_1_643 B K H g)

omit g in
theorem ec48127_4474_1_645 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real ec48127_4474_1_258 ec48127_4474_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_307 ec48127_4474_1_315) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_571 B K H a ec48127_4474_1_59 ec48127_4474_1_258 ec48127_4474_1_307 ec48127_4474_1_315 (ec48127_4474_1_564 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47824)) (ec48127_4474_1_603 B K H a)) (ec48127_4474_1_604 B K H a)

omit g in
theorem ec48127_4474_1_646 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_307 ec48127_4474_1_315) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_645 B K H a ec48127_4474_1_311

omit g in
theorem ec48127_4474_1_647 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 4185)) ec48127_4474_1_428) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_428 Bool.false (nat_lit 4185) (ec48127_4474_1_646 B K H a)

omit g in
theorem ec48127_4474_1_648 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.add ec48127_4474_1_202 ec48127_4474_1_237) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_494 B K ec48127_4474_1_89 (ec48127_4474_1_260 B) ec48127_4474_1_202 ec48127_4474_1_237 (ec48127_4474_1_490 B K ec48127_4474_1_59 ec48127_4474_1_163 (nat_lit 6375) (ec48127_4474_1_488 B K (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26268)) (ec48127_4474_1_581 B K))) (ec48127_4474_1_491 B K (ec48127_4474_1_250 B) ec48127_4474_1_223 (nat_lit 64) (ec48127_4474_1_484 B K ec48127_4474_1_31 (ec48127_4474_1_250 B) (ec48127_4474_1_361 B K) (ec48127_4474_1_543 B K))) (ec48127_4474_1_644 B K H g)

omit g in
theorem ec48127_4474_1_649 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) ec48127_4474_1_445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.add ec48127_4474_1_306 ec48127_4474_1_445) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_489 B K ec48127_4474_1_306 ec48127_4474_1_445 Bool.false Bool.false (ec48127_4474_1_648 B K H g)

omit g in
theorem ec48127_4474_1_650 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_4474_1_224 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_8 K) (ec48127_4474_1_80 B K H a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_357 ec48127_4474_1_466) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4474_1_567 B K H a) (ec48127_4474_1_224 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_8 K) (ec48127_4474_1_80 B K H a)) ec48127_4474_1_357 ec48127_4474_1_466 (ec48127_4474_1_564 B K H a ec48127_4474_1_193 (ec48127_4474_1_224 B K H a) (ec48127_4474_1_512 B K) (ec48127_4474_1_595 B K H a)) (ec48127_4474_1_628 B K H a)

omit g in
theorem ec48127_4474_1_651 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec48127_4474_1_291 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_224 B K H a) ec48127_4474_1_267) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_372 ec48127_4474_1_462) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_574 B K H a (ec48127_4474_1_291 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_224 B K H a) ec48127_4474_1_267) ec48127_4474_1_372 ec48127_4474_1_462 (ec48127_4474_1_564 B K H a ec48127_4474_1_247 (ec48127_4474_1_291 B K H a) (ec48127_4474_1_537 B K H a) (ec48127_4474_1_592 B K H a)) (ec48127_4474_1_636 B K H a)

omit g in
theorem ec48127_4474_1_652 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_487 B K) (Nat.add ec48127_4474_1_306 ec48127_4474_1_445) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_649 B K H g (ec48127_4474_1_489 B K ec48127_4474_1_259 ec48127_4474_1_374 Bool.false Bool.false (ec48127_4474_1_492 B K ec48127_4474_1_242 Bool.false (nat_lit 63) (ec48127_4474_1_494 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_8 K) (nat_lit 0) ec48127_4474_1_236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4474_1_487 B K)) (ec48127_4474_1_484 B K ec48127_4474_1_75 (ec48127_4474_1_8 K) (ec48127_4474_1_437 B K) (ec48127_4474_1_486 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_107 (ec48127_4474_1_8 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_4474_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48127_4474_1_59 K (ec48127_4474_1_50 B K H g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec48127_4474_1_492 B K ec48127_4474_1_369 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_4474_1_487 B K) (ec48127_4474_1_270 B K) (ec48127_4474_1_289 B K) ec48127_4474_1_316 ec48127_4474_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_4474_1_487 B K) (ec48127_4474_1_250 B) (ec48127_4474_1_8 K) ec48127_4474_1_225 ec48127_4474_1_238 (ec48127_4474_1_488 B K ec48127_4474_1_31 (ec48127_4474_1_250 B) (ec48127_4474_1_361 B K) (ec48127_4474_1_543 B K)) (ec48127_4474_1_488 B K ec48127_4474_1_75 (ec48127_4474_1_8 K) (ec48127_4474_1_437 B K) (ec48127_4474_1_486 B K))) (ec48127_4474_1_484 B K ec48127_4474_1_23 (ec48127_4474_1_289 B K) ec48127_4474_1_173 (ec48127_4474_1_563 B K)) (ec48127_4474_1_588 B K H g))))

omit g in
theorem ec48127_4474_1_653 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_521 ec48127_4474_1_482) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_615 B K H a (ec48127_4474_1_624 B K H a)

omit g in
theorem ec48127_4474_1_654 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_4474_1_289 B K) (ec48127_4474_1_270 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_461 ec48127_4474_1_322) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_638 B K H a (ec48127_4474_1_566 B K H a ec48127_4474_1_36 (ec48127_4474_1_289 B K) ec48127_4474_1_333 (ec48127_4474_1_600 B K H a))

omit g in
theorem ec48127_4474_1_655 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_4474_1_89 (ec48127_4474_1_298 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K) (Nat.add ec48127_4474_1_306 ec48127_4474_1_445) ec48127_4474_1_89 (ec48127_4474_1_298 B K) (Nat.mul (nat_lit 6375) ec48127_4474_1_146) (Nat.mul (nat_lit 64) ec48127_4474_1_208) (ec48127_4474_1_491 B K ec48127_4474_1_59 ec48127_4474_1_146 (nat_lit 6375) (ec48127_4474_1_484 B K (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26268)) (ec48127_4474_1_581 B K))) (ec48127_4474_1_490 B K (ec48127_4474_1_289 B K) ec48127_4474_1_208 (nat_lit 64) (ec48127_4474_1_488 B K ec48127_4474_1_23 (ec48127_4474_1_289 B K) ec48127_4474_1_173 (ec48127_4474_1_563 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_4474_1_652 B K H g)

omit g in
theorem ec48127_4474_1_656 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_461 ec48127_4474_1_322) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_654 B K H a (ec48127_4474_1_588 B K H g)

omit g in
theorem ec48127_4474_1_657 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_465 ec48127_4474_1_501) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_642 B K H a (ec48127_4474_1_572 B K H a ec48127_4474_1_496 Bool.false (nat_lit 127) (ec48127_4474_1_571 B K H a ec48127_4474_1_26 ec48127_4474_1_337 ec48127_4474_1_375 ec48127_4474_1_366 (ec48127_4474_1_564 B K H a ec48127_4474_1_255 ec48127_4474_1_26 (ec48127_4474_1_546 B K H a) (ec48127_4474_1_591 B K H a)) (ec48127_4474_1_566 B K H a ec48127_4474_1_239 ec48127_4474_1_337 (ec48127_4474_1_524 B K H a) (ec48127_4474_1_593 B K H a)) ec48127_4474_1_431))

omit g in
theorem ec48127_4474_1_658 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ (nat_lit 63)) ec48127_4474_1_505) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_572 B K H a ec48127_4474_1_505 Bool.false (nat_lit 63) (ec48127_4474_1_656 B K H a g)

omit g in
theorem ec48127_4474_1_659 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) (Nat.add ec48127_4474_1_170 ec48127_4474_1_230) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_473 B K) ec48127_4474_1_89 (ec48127_4474_1_298 B K) ec48127_4474_1_170 ec48127_4474_1_230 (ec48127_4474_1_477 B K ec48127_4474_1_59 ec48127_4474_1_116 (nat_lit 6375) (ec48127_4474_1_470 B K (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1687945472)) (ec48127_4474_1_559 B K))) (ec48127_4474_1_475 B K (ec48127_4474_1_289 B K) ec48127_4474_1_201 (nat_lit 64) (ec48127_4474_1_469 B K ec48127_4474_1_33 (ec48127_4474_1_289 B K) (ec48127_4474_1_354 B K) (ec48127_4474_1_468 B K))) (ec48127_4474_1_655 B K H g)

omit g in
theorem ec48127_4474_1_660 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) (Nat.mul (Nat.succ (nat_lit 65535)) ec48127_4474_1_288) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_474 B K ec48127_4474_1_288 Bool.false (nat_lit 65535) (ec48127_4474_1_659 B K H g)

omit g in
theorem ec48127_4474_1_661 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_495 ec48127_4474_1_483) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_625 B K H a (ec48127_4474_1_630 B K H a g)

omit g in
theorem ec48127_4474_1_662 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) ec48127_4474_1_356 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) (Nat.add ec48127_4474_1_302 ec48127_4474_1_356) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_473 B K) ec48127_4474_1_302 ec48127_4474_1_356 Bool.false Bool.true (ec48127_4474_1_660 B K H g)

omit g in
theorem ec48127_4474_1_663 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_525 ec48127_4474_1_541) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_525 ec48127_4474_1_541 Bool.false Bool.false (ec48127_4474_1_657 B K H a)

omit g in
theorem ec48127_4474_1_664 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_327 ec48127_4474_1_430) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_613 B K H a (ec48127_4474_1_647 B K H a)

omit g in
theorem ec48127_4474_1_668 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_509 ec48127_4474_1_526) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_509 ec48127_4474_1_526 Bool.false Bool.false (ec48127_4474_1_572 B K H a ec48127_4474_1_506 Bool.false (nat_lit 127) (ec48127_4474_1_571 B K H a ec48127_4474_1_58 ec48127_4474_1_25 ec48127_4474_1_417 ec48127_4474_1_385 (ec48127_4474_1_576 B K H a ec48127_4474_1_27 ec48127_4474_1_408 (nat_lit 10) (ec48127_4474_1_564 B K H a ec48127_4474_1_283 ec48127_4474_1_27 (ec48127_4474_1_560 B K H a) (ec48127_4474_1_565 B K H a))) (ec48127_4474_1_566 B K H a ec48127_4474_1_276 ec48127_4474_1_25 (ec48127_4474_1_556 B K H a) (ec48127_4474_1_584 B K H a)) ec48127_4474_1_94)) (ec48127_4474_1_661 B K H a g)

omit g in
theorem ec48127_4474_1_669 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) ec48127_4474_1_580 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_548 ec48127_4474_1_580) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_575 B K H a ec48127_4474_1_548 ec48127_4474_1_580 Bool.false Bool.true (ec48127_4474_1_668 B K H a g)

omit g in
theorem ec48127_4474_1_670 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add ec48127_4474_1_525 ec48127_4474_1_541) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_663 B K H a (ec48127_4474_1_653 B K H a)

omit g in
theorem ec48127_4474_1_672 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_438 B K H a

omit g in
theorem ec48127_4474_1_673 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) ec48127_4474_1_44 (ec48127_4474_1_355 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_529 B K H a

omit g in
theorem ec48127_4474_1_674 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_43 B K H a) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_43 B K H a) → @LE.le.{0} Real Real.instLE (ec48127_4474_1_43 B K H a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_43 B K H a)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec48127_4474_1_43 B K H a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_43 B K H a))))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_145 B K H a

omit g in
theorem ec48127_4474_1_679 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_4474_1_207 B K H a) ec48127_4474_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_207 B K H a) ec48127_4474_1_59) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_252 B K H a

omit g in
theorem ec48127_4474_1_680 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) ec48127_4474_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_70 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_561 B K H a

omit g in
theorem ec48127_4474_1_681 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_575 B K H a

omit g in
theorem ec48127_4474_1_682 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) ec48127_4474_1_47 (ec48127_4474_1_353 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_530 B K H a

omit g in
theorem ec48127_4474_1_683 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) ec48127_4474_1_243 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add ec48127_4474_1_243 l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_400 B K H a

omit g in
theorem ec48127_4474_1_684 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) (ec48127_4474_1_207 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_82 ec48127_4474_1_44) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_528 B K H a

omit g in
theorem ec48127_4474_1_685 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_82 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_442 B K H a

omit g in
theorem ec48127_4474_1_687 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) ec48127_4474_1_9 ec48127_4474_1_165 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_550 B K H a

omit g in
theorem ec48127_4474_1_688 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) ec48127_4474_1_119 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.mul (Nat.succ n) ec48127_4474_1_119) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_368 B K H a

omit g in
theorem ec48127_4474_1_690 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add (nat_lit 0) ec48127_4474_1_77) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_534 B K H a

omit g in
theorem ec48127_4474_1_691 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_70 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_435 B K H a

omit g in
theorem ec48127_4474_1_695 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_4474_1_207 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_53 ec48127_4474_1_19) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_498 B K H a

omit g in
theorem ec48127_4474_1_696 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_567 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_572 B K H a

omit g in
theorem ec48127_4474_1_697 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_70 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_432 B K H a

omit g in
theorem ec48127_4474_1_698 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_82 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_441 B K H a

omit g in
theorem ec48127_4474_1_699 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K)) → @LT.lt.{0} Real Real.instLT (ec48127_4474_1_671 B K) (ec48127_4474_1_686 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48127_4474_1_686 B K H a) (ec48127_4474_1_671 B K) h

omit g in
@[reducible] noncomputable def ec48127_4810_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_37

omit g in
@[reducible] noncomputable def ec48127_4810_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_41

omit g in
@[reducible] noncomputable def ec48127_4810_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_43

omit g in
@[reducible] noncomputable def ec48127_4810_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_37

omit g in
@[reducible] noncomputable def ec48127_4810_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_41

omit g in
@[reducible] noncomputable def ec48127_4810_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_43

omit g in
@[reducible] noncomputable def ec48127_4810_1_59 :
    Nat :=
  ec48127_4810_1_52 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_62 :
    Nat :=
  ec48127_4810_1_56 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_63 :
    Nat :=
  ec48127_4810_1_49 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_67 :
    Nat :=
  ec48127_4810_1_55 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_69 :
    Nat :=
  ec48127_4810_1_48 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_71 :
    Nat :=
  ec48127_4810_1_51 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_70

omit g in
@[reducible] noncomputable def ec48127_4810_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_64

omit g in
@[reducible] noncomputable def ec48127_4810_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_64

omit g in
@[reducible] noncomputable def ec48127_4810_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_61

omit g in
@[reducible] noncomputable def ec48127_4810_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_72

omit g in
@[reducible] noncomputable def ec48127_4810_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_72

omit g in
@[reducible] noncomputable def ec48127_4810_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_73

omit g in
@[reducible] noncomputable def ec48127_4810_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_61

omit g in
@[reducible] noncomputable def ec48127_4810_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_73

omit g in
@[reducible] noncomputable def ec48127_4810_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_70

omit g in
@[reducible] noncomputable def ec48127_4810_1_94 :
    Nat :=
  ec48127_4810_1_75 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_95 :
    Nat :=
  ec48127_4810_1_56 ec48127_4810_1_5

omit g in
@[reducible] noncomputable def ec48127_4810_1_96 :
    Nat :=
  ec48127_4810_1_82 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_98 :
    Nat :=
  ec48127_4810_1_84 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_99 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_4810_1_71

omit g in
@[reducible] noncomputable def ec48127_4810_1_101 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4810_1_62

omit g in
@[reducible] noncomputable def ec48127_4810_1_103 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_4810_1_69

omit g in
@[reducible] noncomputable def ec48127_4810_1_104 :
    Nat :=
  ec48127_4810_1_77 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_105 :
    Nat :=
  ec48127_4810_1_83 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_107 :
    Nat :=
  ec48127_4810_1_81 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_108 :
    Nat :=
  ec48127_4810_1_92 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_110 :
    Nat :=
  ec48127_4810_1_85 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_111 :
    Nat :=
  ec48127_4810_1_93 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_112 :
    Nat :=
  ec48127_4810_1_48 ec48127_4810_1_14

omit g in
@[reducible] noncomputable def ec48127_4810_1_113 :
    Nat :=
  Nat.mul (nat_lit 2814749762602891652104191) ec48127_4810_1_67

omit g in
@[reducible] noncomputable def ec48127_4810_1_114 :
    Nat :=
  ec48127_4810_1_79 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_115 :
    Nat :=
  ec48127_4810_1_52 ec48127_4810_1_14

omit g in
@[reducible] noncomputable def ec48127_4810_1_116 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4810_1_63

omit g in
@[reducible] noncomputable def ec48127_4810_1_118 :
    Nat :=
  ec48127_4810_1_49 ec48127_4810_1_6

omit g in
@[reducible] noncomputable def ec48127_4810_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_102

omit g in
@[reducible] noncomputable def ec48127_4810_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_102

omit g in
@[reducible] noncomputable def ec48127_4810_1_123 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_4810_1_111

omit g in
@[reducible] noncomputable def ec48127_4810_1_124 :
    Nat :=
  ec48127_4810_1_75 ec48127_4810_1_15

omit g in
@[reducible] noncomputable def ec48127_4810_1_127 :
    Nat :=
  ec48127_4810_1_79 ec48127_4810_1_0

omit g in
@[reducible] noncomputable def ec48127_4810_1_131 :
    Nat :=
  ec48127_4810_1_93 ec48127_4810_1_15

omit g in
@[reducible] noncomputable def ec48127_4810_1_132 :
    Nat :=
  ec48127_4810_1_81 ec48127_4810_1_4

omit g in
@[reducible] noncomputable def ec48127_4810_1_133 :
    Nat :=
  ec48127_4810_1_92 ec48127_4810_1_12

omit g in
@[reducible] noncomputable def ec48127_4810_1_134 :
    Nat :=
  ec48127_4810_1_120 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_135 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_4810_1_96

omit g in
@[reducible] noncomputable def ec48127_4810_1_136 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_4810_1_115

omit g in
@[reducible] noncomputable def ec48127_4810_1_140 :
    Nat :=
  Nat.mul (nat_lit 655359998951424) ec48127_4810_1_105

omit g in
@[reducible] noncomputable def ec48127_4810_1_144 :
    Nat :=
  ec48127_4810_1_82 ec48127_4810_1_19

omit g in
@[reducible] noncomputable def ec48127_4810_1_146 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_4810_1_110

omit g in
@[reducible] noncomputable def ec48127_4810_1_147 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_4810_1_107

omit g in
@[reducible] noncomputable def ec48127_4810_1_148 :
    Nat :=
  Nat.mul (nat_lit 42949672891279474688) ec48127_4810_1_94

omit g in
@[reducible] noncomputable def ec48127_4810_1_149 :
    Nat :=
  ec48127_4810_1_85 ec48127_4810_1_4

omit g in
@[reducible] noncomputable def ec48127_4810_1_150 :
    Nat :=
  Nat.mul (nat_lit 2814749762602891652104192) ec48127_4810_1_108

omit g in
@[reducible] noncomputable def ec48127_4810_1_152 :
    Nat :=
  ec48127_4810_1_84 ec48127_4810_1_12

omit g in
@[reducible] noncomputable def ec48127_4810_1_154 :
    Nat :=
  ec48127_4810_1_122 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2814749762602891652104189)) ec48127_4810_1_116

omit g in
@[reducible] noncomputable def ec48127_4810_1_160 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec48127_4810_1_101

omit g in
@[reducible] noncomputable def ec48127_4810_1_161 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_124

omit g in
@[reducible] noncomputable def ec48127_4810_1_163 :
    Nat :=
  ec48127_4810_1_83 ec48127_4810_1_39

omit g in
@[reducible] noncomputable def ec48127_4810_1_164 :
    Nat :=
  ec48127_4810_1_81 ec48127_4810_1_33

omit g in
@[reducible] noncomputable def ec48127_4810_1_165 :
    Nat :=
  ec48127_4810_1_82 ec48127_4810_1_39

omit g in
@[reducible] noncomputable def ec48127_4810_1_166 :
    Nat :=
  ec48127_4810_1_79 ec48127_4810_1_36

omit g in
@[reducible] noncomputable def ec48127_4810_1_167 :
    Nat :=
  ec48127_4810_1_84 ec48127_4810_1_45

omit g in
@[reducible] noncomputable def ec48127_4810_1_168 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_149

omit g in
@[reducible] noncomputable def ec48127_4810_1_169 :
    Nat :=
  ec48127_4810_1_77 ec48127_4810_1_36

omit g in
@[reducible] noncomputable def ec48127_4810_1_170 :
    Nat :=
  ec48127_4810_1_120 ec48127_4810_1_16

omit g in
@[reducible] noncomputable def ec48127_4810_1_171 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4810_1_134

omit g in
@[reducible] noncomputable def ec48127_4810_1_172 :
    Nat :=
  ec48127_4810_1_93 ec48127_4810_1_46

omit g in
@[reducible] noncomputable def ec48127_4810_1_173 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_4810_1_154

omit g in
@[reducible] noncomputable def ec48127_4810_1_174 :
    Nat :=
  Nat.mul (nat_lit 7) ec48127_4810_1_134

omit g in
@[reducible] noncomputable def ec48127_4810_1_176 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_163

omit g in
@[reducible] noncomputable def ec48127_4810_1_178 :
    Nat :=
  ec48127_4810_1_120 ec48127_4810_1_32

omit g in
@[reducible] noncomputable def ec48127_4810_1_179 :
    Nat :=
  ec48127_4810_1_122 ec48127_4810_1_32

omit g in
@[reducible] noncomputable def ec48127_4810_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec48127_4810_1_171

omit g in
@[reducible] noncomputable def ec48127_4810_1_184 :
    Nat :=
  Nat.add ec48127_4810_1_179 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec48127_4810_1_185 :
    Nat :=
  ec48127_4810_1_120 ec48127_4810_1_58

omit g in
@[reducible] noncomputable def ec48127_4810_1_187 :
    Nat :=
  ec48127_4810_1_122 ec48127_4810_1_58

omit g in
@[reducible] noncomputable def ec48127_4810_1_191 :
    Nat :=
  Nat.add ec48127_4810_1_99 ec48127_4810_1_95

omit g in
@[reducible] noncomputable def ec48127_4810_1_193 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_4810_1_187

omit g in
@[reducible] noncomputable def ec48127_4810_1_194 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4810_1_185

omit g in
@[reducible] noncomputable def ec48127_4810_1_196 :
    Nat :=
  Nat.add ec48127_4810_1_113 ec48127_4810_1_118

omit g in
@[reducible] noncomputable def ec48127_4810_1_198 :
    Nat :=
  ec48127_4810_1_20 ec48127_4810_1_184

omit g in
@[reducible] noncomputable def ec48127_4810_1_205 :
    Nat :=
  Nat.add ec48127_4810_1_148 ec48127_4810_1_131

omit g in
@[reducible] noncomputable def ec48127_4810_1_206 :
    Nat :=
  Nat.add ec48127_4810_1_167 ec48127_4810_1_98

omit g in
@[reducible] noncomputable def ec48127_4810_1_207 :
    Nat :=
  Nat.add ec48127_4810_1_146 ec48127_4810_1_132

omit g in
@[reducible] noncomputable def ec48127_4810_1_209 :
    Nat :=
  Nat.add ec48127_4810_1_169 ec48127_4810_1_104

omit g in
@[reducible] noncomputable def ec48127_4810_1_213 :
    Nat :=
  Nat.add ec48127_4810_1_144 ec48127_4810_1_135

omit g in
@[reducible] noncomputable def ec48127_4810_1_214 :
    Nat :=
  Nat.add ec48127_4810_1_150 ec48127_4810_1_152

omit g in
@[reducible] noncomputable def ec48127_4810_1_215 :
    Nat :=
  Nat.add ec48127_4810_1_114 ec48127_4810_1_169

omit g in
@[reducible] noncomputable def ec48127_4810_1_217 :
    Nat :=
  Nat.add ec48127_4810_1_172 ec48127_4810_1_123

omit g in
@[reducible] noncomputable def ec48127_4810_1_218 :
    Nat :=
  Nat.add ec48127_4810_1_164 ec48127_4810_1_147

omit g in
@[reducible] noncomputable def ec48127_4810_1_221 :
    Nat :=
  Nat.add ec48127_4810_1_140 ec48127_4810_1_165

omit g in
@[reducible] noncomputable def ec48127_4810_1_222 :
    Nat :=
  ec48127_4810_1_8 ec48127_4810_1_205

omit g in
@[reducible] noncomputable def ec48127_4810_1_223 :
    Nat :=
  ec48127_4810_1_8 ec48127_4810_1_207

omit g in
@[reducible] noncomputable def ec48127_4810_1_225 :
    Nat :=
  Nat.add ec48127_4810_1_173 ec48127_4810_1_170

omit g in
@[reducible] noncomputable def ec48127_4810_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_224

omit g in
@[reducible] noncomputable def ec48127_4810_1_227 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_224

omit g in
@[reducible] noncomputable def ec48127_4810_1_229 :
    Nat :=
  ec48127_4810_1_8 ec48127_4810_1_221

omit g in
@[reducible] noncomputable def ec48127_4810_1_230 :
    Nat :=
  ec48127_4810_1_227 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_231 :
    Nat :=
  ec48127_4810_1_226 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_233 :
    Nat :=
  ec48127_4810_1_20 ec48127_4810_1_225

omit g in
@[reducible] noncomputable def ec48127_4810_1_234 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_10

omit g in
@[reducible] noncomputable def ec48127_4810_1_235 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_4810_1_231

omit g in
@[reducible] noncomputable def ec48127_4810_1_236 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_10

omit g in
@[reducible] noncomputable def ec48127_4810_1_237 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_4810_1_230

omit g in
@[reducible] noncomputable def ec48127_4810_1_238 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_4810_1_230

omit g in
@[reducible] noncomputable def ec48127_4810_1_239 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4810_1_230

omit g in
theorem ec48127_4810_1_241 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_41 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)

omit g in
theorem ec48127_4810_1_243 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_41 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)

omit g in
theorem ec48127_4810_1_245 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) ec48127_4810_1_41 (ec48127_4810_1_219 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_246 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_4810_1_234

omit g in
@[reducible] noncomputable def ec48127_4810_1_247 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_47

omit g in
@[reducible] noncomputable def ec48127_4810_1_248 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_47

omit g in
theorem ec48127_4810_1_249 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_244 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_244 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_244 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_244 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_250 :
    Nat :=
  Nat.add ec48127_4810_1_193 ec48127_4810_1_174

omit g in
@[reducible] noncomputable def ec48127_4810_1_251 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_4810_1_236

omit g in
@[reducible] noncomputable def ec48127_4810_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64903710731684884131732610440232959)) ec48127_4810_1_239

omit g in
@[reducible] noncomputable def ec48127_4810_1_253 :
    Nat :=
  Nat.add ec48127_4810_1_133 ec48127_4810_1_206

omit g in
@[reducible] noncomputable def ec48127_4810_1_254 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_68

omit g in
@[reducible] noncomputable def ec48127_4810_1_255 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_68

omit g in
@[reducible] noncomputable def ec48127_4810_1_256 :
    Nat :=
  Nat.add ec48127_4810_1_127 ec48127_4810_1_209

omit g in
@[reducible] noncomputable def ec48127_4810_1_258 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec48127_4810_1_250

omit g in
@[reducible] noncomputable def ec48127_4810_1_260 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_117

omit g in
@[reducible] noncomputable def ec48127_4810_1_264 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_117

omit g in
theorem ec48127_4810_1_266 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_61 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)

omit g in
theorem ec48127_4810_1_267 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)

omit g in
theorem ec48127_4810_1_268 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) ec48127_4810_1_61 (ec48127_4810_1_232 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)

omit g in
theorem ec48127_4810_1_269 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_61 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_272 :
    Nat :=
  Nat.add ec48127_4810_1_168 ec48127_4810_1_218

omit g in
@[reducible] noncomputable def ec48127_4810_1_273 :
    Nat :=
  Nat.add ec48127_4810_1_161 ec48127_4810_1_217

omit g in
@[reducible] noncomputable def ec48127_4810_1_274 :
    Nat :=
  Nat.add ec48127_4810_1_176 ec48127_4810_1_213

omit g in
@[reducible] noncomputable def ec48127_4810_1_275 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_125

omit g in
@[reducible] noncomputable def ec48127_4810_1_276 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_125

omit g in
theorem ec48127_4810_1_277 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_270 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_270 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_270 K)

omit g in
theorem ec48127_4810_1_278 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_72 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)

omit g in
theorem ec48127_4810_1_280 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) ec48127_4810_1_72 (ec48127_4810_1_240 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)

omit g in
theorem ec48127_4810_1_281 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_72 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)

omit g in
theorem ec48127_4810_1_283 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)

omit g in
theorem ec48127_4810_1_284 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_279 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_285 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_162

omit g in
theorem ec48127_4810_1_286 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_279 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_279 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_288 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_162

omit g in
@[reducible] noncomputable def ec48127_4810_1_289 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_177

omit g in
@[reducible] noncomputable def ec48127_4810_1_290 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_288

omit g in
@[reducible] noncomputable def ec48127_4810_1_291 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_177

omit g in
theorem ec48127_4810_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 ec48127_4810_1_37 ec48127_4810_1_263 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263

omit g in
theorem ec48127_4810_1_294 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263

omit g in
theorem ec48127_4810_1_295 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263

omit g in
@[reducible] noncomputable def ec48127_4810_1_296 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_186

omit g in
theorem ec48127_4810_1_297 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4810_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4810_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4810_1_292

omit g in
@[reducible] noncomputable def ec48127_4810_1_298 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_186

omit g in
theorem ec48127_4810_1_300 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4810_1_292 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_4810_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_4810_1_292

omit g in
@[reducible] noncomputable def ec48127_4810_1_302 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_188

omit g in
@[reducible] noncomputable def ec48127_4810_1_303 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_188

omit g in
@[reducible] noncomputable def ec48127_4810_1_304 :
    Nat :=
  Nat.add ec48127_4810_1_233 ec48127_4810_1_180

omit g in
@[reducible] noncomputable def ec48127_4810_1_305 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_302

omit g in
@[reducible] noncomputable def ec48127_4810_1_306 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_201

omit g in
@[reducible] noncomputable def ec48127_4810_1_307 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_201

omit g in
@[reducible] noncomputable def ec48127_4810_1_309 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_211

omit g in
@[reducible] noncomputable def ec48127_4810_1_310 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_306

omit g in
@[reducible] noncomputable def ec48127_4810_1_311 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_211

omit g in
@[reducible] noncomputable def ec48127_4810_1_313 :
    Nat :=
  ec48127_4810_1_227 ec48127_4810_1_220

omit g in
@[reducible] noncomputable def ec48127_4810_1_314 :
    Nat :=
  ec48127_4810_1_226 ec48127_4810_1_220

omit g in
@[reducible] noncomputable def ec48127_4810_1_315 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4810_1_309

omit g in
theorem ec48127_4810_1_318 :
    ∀ (K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_270 K) ec48127_4810_1_53 ec48127_4810_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_270 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4810_1_53) (Nat.mul n ec48127_4810_1_107) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_270 K) ec48127_4810_1_53 ec48127_4810_1_107

omit g in
theorem ec48127_4810_1_320 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (a_1 : @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Norm.norm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@SeminormedAddGroup.toNorm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@SeminormedAddCommGroup.toSeminormedAddGroup.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_228 B K H a)))) a_1) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @norm_nonneg.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@SeminormedAddCommGroup.toSeminormedAddGroup.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_228 B K H a)))

omit g in
theorem ec48127_4810_1_321 :
    ∀ (K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) ec48127_4810_1_53 ec48127_4810_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_279 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4810_1_53) (Nat.mul n ec48127_4810_1_96) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_279 K) ec48127_4810_1_53 ec48127_4810_1_96

omit g in
@[reducible] noncomputable def ec48127_4810_1_322 :
    Nat :=
  Nat.add ec48127_4810_1_198 ec48127_4810_1_258

omit g in
theorem ec48127_4810_1_323 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312

omit g in
theorem ec48127_4810_1_325 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 ec48127_4810_1_43 ec48127_4810_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312

omit g in
theorem ec48127_4810_1_326 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312

omit g in
theorem ec48127_4810_1_327 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)

omit g in
theorem ec48127_4810_1_329 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_73 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)

omit g in
theorem ec48127_4810_1_330 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_64 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)

omit g in
theorem ec48127_4810_1_331 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_64 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)

omit g in
theorem ec48127_4810_1_332 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)

omit g in
theorem ec48127_4810_1_333 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_73 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)

omit g in
theorem ec48127_4810_1_334 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) ec48127_4810_1_73 (ec48127_4810_1_317 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)

omit g in
theorem ec48127_4810_1_336 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) ec48127_4810_1_64 (ec48127_4810_1_316 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_337 :
    Nat :=
  Nat.add ec48127_4810_1_248 ec48127_4810_1_237

omit g in
@[reducible] noncomputable def ec48127_4810_1_339 :
    Nat :=
  Nat.add ec48127_4810_1_246 ec48127_4810_1_238

omit g in
@[reducible] noncomputable def ec48127_4810_1_340 :
    Nat :=
  Nat.add ec48127_4810_1_254 ec48127_4810_1_237

omit g in
@[reducible] noncomputable def ec48127_4810_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 536870911)) ec48127_4810_1_339

omit g in
@[reducible] noncomputable def ec48127_4810_1_342 :
    Nat :=
  Nat.add ec48127_4810_1_247 ec48127_4810_1_254

omit g in
@[reducible] noncomputable def ec48127_4810_1_344 :
    Nat :=
  Nat.add ec48127_4810_1_275 ec48127_4810_1_237

omit g in
@[reducible] noncomputable def ec48127_4810_1_345 :
    Nat :=
  ec48127_4810_1_18 ec48127_4810_1_342

omit g in
@[reducible] noncomputable def ec48127_4810_1_347 :
    Nat :=
  Nat.add ec48127_4810_1_235 ec48127_4810_1_289

omit g in
@[reducible] noncomputable def ec48127_4810_1_348 :
    Nat :=
  Nat.add ec48127_4810_1_289 ec48127_4810_1_237

omit g in
theorem ec48127_4810_1_351 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) ec48127_4810_1_102 (ec48127_4810_1_338 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)

omit g in
theorem ec48127_4810_1_352 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_102 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)

omit g in
theorem ec48127_4810_1_353 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_102 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)

omit g in
theorem ec48127_4810_1_354 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)

omit g in
theorem ec48127_4810_1_355 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4810_1_350 K)

omit g in
theorem ec48127_4810_1_356 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_350 K)

omit g in
theorem ec48127_4810_1_357 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_350 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_358 :
    Nat :=
  Nat.add ec48127_4810_1_276 ec48127_4810_1_260

omit g in
theorem ec48127_4810_1_359 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_350 K)

omit g in
theorem ec48127_4810_1_360 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_350 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_350 K)

omit g in
theorem ec48127_4810_1_361 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_350 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_350 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_362 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3518437208883174)) ec48127_4810_1_347

omit g in
theorem ec48127_4810_1_363 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_70 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)

omit g in
theorem ec48127_4810_1_364 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) ec48127_4810_1_70 (ec48127_4810_1_343 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)

omit g in
theorem ec48127_4810_1_365 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)

omit g in
theorem ec48127_4810_1_368 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_70 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)

omit g in
theorem ec48127_4810_1_369 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_366 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_366 B K)

omit g in
theorem ec48127_4810_1_370 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_366 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_371 :
    Nat :=
  Nat.add ec48127_4810_1_298 ec48127_4810_1_251

omit g in
@[reducible] noncomputable def ec48127_4810_1_372 :
    Nat :=
  ec48127_4810_1_7 ec48127_4810_1_358

omit g in
@[reducible] noncomputable def ec48127_4810_1_373 :
    Nat :=
  Nat.add ec48127_4810_1_291 ec48127_4810_1_285

omit g in
theorem ec48127_4810_1_374 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) ec48127_4810_1_6 ec48127_4810_1_130 :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) ec48127_4810_1_6 (ec48127_4810_1_109 B K) ec48127_4810_1_130 (ec48127_4810_1_245 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_375 :
    Nat :=
  Nat.add ec48127_4810_1_255 ec48127_4810_1_311

omit g in
@[reducible] noncomputable def ec48127_4810_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3518437208883199)) ec48127_4810_1_373

omit g in
@[reducible] noncomputable def ec48127_4810_1_378 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_4810_1_375

omit g in
@[reducible] noncomputable def ec48127_4810_1_379 :
    Nat :=
  Nat.add ec48127_4810_1_264 ec48127_4810_1_313

omit g in
@[reducible] noncomputable def ec48127_4810_1_380 :
    Nat :=
  ec48127_4810_1_7 ec48127_4810_1_379

omit g in
theorem ec48127_4810_1_381 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) ec48127_4810_1_53 ec48127_4810_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4810_1_53) (Nat.mul n ec48127_4810_1_111) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_366 B K) ec48127_4810_1_53 ec48127_4810_1_111

omit g in
@[reducible] noncomputable def ec48127_4810_1_383 :
    Nat :=
  Nat.add ec48127_4810_1_303 ec48127_4810_1_307

omit g in
theorem ec48127_4810_1_384 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) ec48127_4810_1_33 (ec48127_4810_1_199 K) :=
  fun (K : Real) ↦ ec48127_4810_1_267 K ec48127_4810_1_33 (Real.exp K) (ec48127_4810_1_199 K) (ec48127_4810_1_268 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_385 :
    Nat :=
  Nat.add ec48127_4810_1_252 ec48127_4810_1_341

omit g in
theorem ec48127_4810_1_387 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) ec48127_4810_1_39 (ec48127_4810_1_190 K) :=
  fun (K : Real) ↦ ec48127_4810_1_283 K ec48127_4810_1_39 (ec48127_4810_1_40 K) (ec48127_4810_1_190 K) (ec48127_4810_1_280 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_388 :
    Nat :=
  Nat.add ec48127_4810_1_290 ec48127_4810_1_344

omit g in
@[reducible] noncomputable def ec48127_4810_1_389 :
    Nat :=
  Nat.add ec48127_4810_1_305 ec48127_4810_1_340

omit g in
@[reducible] noncomputable def ec48127_4810_1_390 :
    Nat :=
  Nat.add ec48127_4810_1_310 ec48127_4810_1_337

omit g in
@[reducible] noncomputable def ec48127_4810_1_391 :
    Nat :=
  ec48127_4810_1_7 ec48127_4810_1_388

omit g in
@[reducible] noncomputable def ec48127_4810_1_392 :
    Nat :=
  ec48127_4810_1_18 ec48127_4810_1_390

omit g in
@[reducible] noncomputable def ec48127_4810_1_393 :
    Nat :=
  ec48127_4810_1_18 ec48127_4810_1_389

omit g in
theorem ec48127_4810_1_394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 ec48127_4810_1_14 ec48127_4810_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 ec48127_4810_1_14 ec48127_4810_1_202 ec48127_4810_1_153 ec48127_4810_1_293

omit g in
theorem ec48127_4810_1_397 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_41 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_241 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416768)) (ec48127_4810_1_374 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_398 :
    Nat :=
  Nat.add ec48127_4810_1_315 ec48127_4810_1_348

omit g in
@[reducible] noncomputable def ec48127_4810_1_399 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec48127_4810_1_398

omit g in
@[reducible] noncomputable def ec48127_4810_1_400 :
    Nat :=
  Nat.add ec48127_4810_1_314 ec48127_4810_1_371

omit g in
@[reducible] noncomputable def ec48127_4810_1_401 :
    Nat :=
  ec48127_4810_1_7 ec48127_4810_1_400

omit g in
@[reducible] noncomputable def ec48127_4810_1_402 :
    Nat :=
  Nat.add ec48127_4810_1_296 ec48127_4810_1_383

omit g in
@[reducible] noncomputable def ec48127_4810_1_403 :
    Nat :=
  ec48127_4810_1_7 ec48127_4810_1_402

omit g in
@[reducible] noncomputable def ec48127_4810_1_404 :
    Nat :=
  Nat.add ec48127_4810_1_345 ec48127_4810_1_372

omit g in
theorem ec48127_4810_1_406 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) ec48127_4810_1_4 ec48127_4810_1_145 :=
  fun (K : Real) ↦ ec48127_4810_1_267 K ec48127_4810_1_4 (ec48127_4810_1_25 K) ec48127_4810_1_145 (ec48127_4810_1_384 K)

omit g in
theorem ec48127_4810_1_407 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) ec48127_4810_1_19 ec48127_4810_1_142 :=
  fun (K : Real) ↦ ec48127_4810_1_283 K ec48127_4810_1_19 (ec48127_4810_1_9 K) ec48127_4810_1_142 (ec48127_4810_1_387 K)

omit g in
theorem ec48127_4810_1_408 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 ec48127_4810_1_5 ec48127_4810_1_126 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 ec48127_4810_1_5 ec48127_4810_1_259 ec48127_4810_1_126 ec48127_4810_1_325

omit g in
theorem ec48127_4810_1_410 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) (ec48127_4810_1_109 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_64 ec48127_4810_1_36) :=
  fun (B K : Real) ↦ ec48127_4810_1_330 B K ec48127_4810_1_36 (ec48127_4810_1_109 B K) (ec48127_4810_1_265 B K) (ec48127_4810_1_336 B K)

omit g in
theorem ec48127_4810_1_411 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) ec48127_4810_1_36 (ec48127_4810_1_265 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_332 B K ec48127_4810_1_36 (ec48127_4810_1_109 B K) (ec48127_4810_1_265 B K) (ec48127_4810_1_336 B K)

omit g in
theorem ec48127_4810_1_412 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) ec48127_4810_1_45 (ec48127_4810_1_271 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_327 B K ec48127_4810_1_45 (ec48127_4810_1_109 B K) (ec48127_4810_1_271 B K) (ec48127_4810_1_334 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_413 :
    Nat :=
  Nat.add ec48127_4810_1_377 ec48127_4810_1_378

omit g in
theorem ec48127_4810_1_415 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_61 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_4810_1_269 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148)) (ec48127_4810_1_406 K)

omit g in
theorem ec48127_4810_1_418 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_72 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_4810_1_278 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204)) (ec48127_4810_1_407 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_419 :
    Nat :=
  Nat.add ec48127_4810_1_362 ec48127_4810_1_401

omit g in
theorem ec48127_4810_1_420 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) ec48127_4810_1_58 (ec48127_4810_1_257 K) :=
  fun (K : Real) ↦ ec48127_4810_1_354 K ec48127_4810_1_58 ec48127_4810_1_202 (ec48127_4810_1_257 K) (ec48127_4810_1_351 K)

omit g in
theorem ec48127_4810_1_421 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) ec48127_4810_1_46 (ec48127_4810_1_282 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_365 B K ec48127_4810_1_46 (ec48127_4810_1_203 B K) (ec48127_4810_1_282 B K) (ec48127_4810_1_364 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_422 :
    Nat :=
  Nat.add ec48127_4810_1_393 ec48127_4810_1_385

omit g in
@[reducible] noncomputable def ec48127_4810_1_425 :
    Nat :=
  Nat.add ec48127_4810_1_391 ec48127_4810_1_399

omit g in
@[reducible] noncomputable def ec48127_4810_1_426 :
    Nat :=
  Nat.add ec48127_4810_1_392 ec48127_4810_1_403

omit g in
theorem ec48127_4810_1_427 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) ec48127_4810_1_0 ec48127_4810_1_141 :=
  fun (B K : Real) ↦ ec48127_4810_1_332 B K ec48127_4810_1_0 (ec48127_4810_1_203 B K) ec48127_4810_1_141 (ec48127_4810_1_411 B K)

omit g in
theorem ec48127_4810_1_428 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) ec48127_4810_1_12 ec48127_4810_1_143 :=
  fun (B K : Real) ↦ ec48127_4810_1_327 B K ec48127_4810_1_12 (ec48127_4810_1_203 B K) ec48127_4810_1_143 (ec48127_4810_1_412 B K)

omit g in
theorem ec48127_4810_1_430 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)

omit g in
theorem ec48127_4810_1_431 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_224 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)

omit g in
theorem ec48127_4810_1_432 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_224 (ec48127_4810_1_429 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)

omit g in
theorem ec48127_4810_1_433 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_224 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)

omit g in
theorem ec48127_4810_1_435 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_436 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_437 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_438 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_439 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_440 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_441 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_442 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_434 B K)

omit g in
theorem ec48127_4810_1_443 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) ec48127_4810_1_32 (ec48127_4810_1_197 K) :=
  fun (K : Real) ↦ ec48127_4810_1_354 K ec48127_4810_1_32 ec48127_4810_1_76 (ec48127_4810_1_197 K) (ec48127_4810_1_420 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_444 :
    Nat :=
  Nat.add ec48127_4810_1_404 ec48127_4810_1_413

omit g in
theorem ec48127_4810_1_445 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) ec48127_4810_1_15 ec48127_4810_1_138 :=
  fun (B K : Real) ↦ ec48127_4810_1_365 B K ec48127_4810_1_15 (ec48127_4810_1_216 B K) ec48127_4810_1_138 (ec48127_4810_1_421 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_446 :
    Nat :=
  Nat.add ec48127_4810_1_380 ec48127_4810_1_425

omit g in
theorem ec48127_4810_1_448 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) ec48127_4810_1_53 ec48127_4810_1_230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4810_1_53) (Nat.mul n ec48127_4810_1_230) :=
  fun (B K : Real) ↦ ec48127_4810_1_442 B K ec48127_4810_1_53 ec48127_4810_1_230

omit g in
theorem ec48127_4810_1_449 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) ec48127_4810_1_16 ec48127_4810_1_139 :=
  fun (K : Real) ↦ ec48127_4810_1_354 K ec48127_4810_1_16 (ec48127_4810_1_25 K) ec48127_4810_1_139 (ec48127_4810_1_443 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_451 :
    Nat :=
  Nat.add ec48127_4810_1_426 ec48127_4810_1_419

omit g in
theorem ec48127_4810_1_452 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_102 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_4810_1_353 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_4810_1_449 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_453 :
    Nat :=
  Nat.add ec48127_4810_1_422 ec48127_4810_1_444

omit g in
@[reducible] noncomputable def ec48127_4810_1_454 :
    Nat :=
  Nat.add ec48127_4810_1_446 ec48127_4810_1_451

omit g in
theorem ec48127_4810_1_455 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_220 (ec48127_4810_1_423 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_220 (ec48127_4810_1_216 B K) (ec48127_4810_1_423 B K) (ec48127_4810_1_432 B K)

omit g in
theorem ec48127_4810_1_456 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_211 (ec48127_4810_1_416 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_211 (ec48127_4810_1_25 K) (ec48127_4810_1_416 B K) (ec48127_4810_1_455 B K)

omit g in
theorem ec48127_4810_1_457 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_259 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312 (Nat.add ec48127_4810_1_160 ec48127_4810_1_191) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_259 (nat_lit 0) (ec48127_4810_1_51 ec48127_4810_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_4810_1_324) (ec48127_4810_1_326 ec48127_4810_1_5 ec48127_4810_1_259 ec48127_4810_1_126 ec48127_4810_1_325) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_4810_1_324 ec48127_4810_1_160 ec48127_4810_1_191 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_4810_1_324 ec48127_4810_1_101 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_4810_1_324 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_53 (nat_lit 0) ec48127_4810_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_4810_1_324) (ec48127_4810_1_323 (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_4810_1_408) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_4810_1_324 ec48127_4810_1_88 ec48127_4810_1_259 ec48127_4810_1_99 ec48127_4810_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_4810_1_324 ec48127_4810_1_53 ec48127_4810_1_71 (nat_lit 10000000000) (ec48127_4810_1_326 (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_4810_1_408)) (ec48127_4810_1_323 ec48127_4810_1_5 ec48127_4810_1_259 ec48127_4810_1_126 ec48127_4810_1_325) ec48127_4810_1_349))) (ec48127_4810_1_44 B K H g)

omit g in
theorem ec48127_4810_1_458 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B K (ec48127_4810_1_457 B K H g) (ec48127_4810_1_35 B K H g)

omit g in
theorem ec48127_4810_1_459 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_201 (ec48127_4810_1_414 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_201 (ec48127_4810_1_13 B) (ec48127_4810_1_414 B K) (ec48127_4810_1_456 B K)

omit g in
theorem ec48127_4810_1_460 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_188 (ec48127_4810_1_405 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_188 (ec48127_4810_1_21 K) (ec48127_4810_1_405 B K) (ec48127_4810_1_459 B K)

omit g in
theorem ec48127_4810_1_461 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_186 (ec48127_4810_1_396 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_186 (ec48127_4810_1_137 B K) (ec48127_4810_1_396 B K) (ec48127_4810_1_460 B K)

omit g in
theorem ec48127_4810_1_462 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)) (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_224 ec48127_4810_1_177) :=
  fun (B K : Real) ↦ ec48127_4810_1_433 B K ec48127_4810_1_177 (Real.exp K) (ec48127_4810_1_386 B K) (ec48127_4810_1_461 B K)

omit g in
theorem ec48127_4810_1_463 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_177 (ec48127_4810_1_386 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_177 (Real.exp K) (ec48127_4810_1_386 B K) (ec48127_4810_1_461 B K)

omit g in
theorem ec48127_4810_1_464 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_162 (ec48127_4810_1_376 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_162 (ec48127_4810_1_40 K) (ec48127_4810_1_376 B K) (ec48127_4810_1_463 B K)

omit g in
theorem ec48127_4810_1_465 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_125 (ec48127_4810_1_346 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_125 (ec48127_4810_1_9 K) (ec48127_4810_1_346 B K) (ec48127_4810_1_464 B K)

omit g in
theorem ec48127_4810_1_466 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_117 (ec48127_4810_1_319 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_117 (ec48127_4810_1_54 K) (ec48127_4810_1_319 B K) (ec48127_4810_1_465 B K)

omit g in
theorem ec48127_4810_1_467 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_68 (ec48127_4810_1_299 B) :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_68 K (ec48127_4810_1_299 B) (ec48127_4810_1_466 B K)

omit g in
theorem ec48127_4810_1_468 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_224 ec48127_4810_1_68) :=
  fun (B K : Real) ↦ ec48127_4810_1_433 B K ec48127_4810_1_68 K (ec48127_4810_1_299 B) (ec48127_4810_1_466 B K)

omit g in
theorem ec48127_4810_1_469 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_47 ec48127_4810_1_262 :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_47 B ec48127_4810_1_262 (ec48127_4810_1_467 B K)

omit g in
theorem ec48127_4810_1_470 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) ec48127_4810_1_10 ec48127_4810_1_128 :=
  fun (B K : Real) ↦ ec48127_4810_1_430 B K ec48127_4810_1_10 ec48127_4810_1_202 ec48127_4810_1_128 (ec48127_4810_1_469 B K)

omit g in
theorem ec48127_4810_1_471 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_224 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_433 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259614842926739536780266446431846400)) (ec48127_4810_1_470 B K)

omit g in
theorem ec48127_4810_1_472 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_4810_1_53) (Nat.mul (nat_lit 1048576) ec48127_4810_1_230) :=
  fun (B K : Real) ↦ ec48127_4810_1_448 B K (nat_lit 1048576) (ec48127_4810_1_471 B K)

omit g in
theorem ec48127_4810_1_473 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT ec48127_4810_1_87 (Real.exp K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_235 ec48127_4810_1_289) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K ec48127_4810_1_87 (Real.exp K) ec48127_4810_1_235 ec48127_4810_1_289 (ec48127_4810_1_440 B K ec48127_4810_1_53 ec48127_4810_1_231 (nat_lit 18446744073709551616) (ec48127_4810_1_431 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259614842926739536780266446431846400)) (ec48127_4810_1_470 B K))) (ec48127_4810_1_462 B K)

omit g in
theorem ec48127_4810_1_474 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) ec48127_4810_1_80) (Nat.add ec48127_4810_1_289 ec48127_4810_1_237) :=
  fun (B K : Real) ↦ ec48127_4810_1_439 B K (Real.exp K) ec48127_4810_1_80 ec48127_4810_1_289 ec48127_4810_1_237 (ec48127_4810_1_462 B K) (ec48127_4810_1_472 B K)

omit g in
theorem ec48127_4810_1_475 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_247 ec48127_4810_1_254) Bool.false :=
  fun (B K : Real) ↦ ec48127_4810_1_441 B K B K ec48127_4810_1_247 ec48127_4810_1_254 (ec48127_4810_1_431 B K ec48127_4810_1_47 B ec48127_4810_1_262 (ec48127_4810_1_467 B K)) (ec48127_4810_1_468 B K)

omit g in
theorem ec48127_4810_1_476 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_247 ec48127_4810_1_254) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_475 B K (ec48127_4810_1_35 B K H g)

omit g in
theorem ec48127_4810_1_477 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (ec48127_4810_1_216 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_137 B K) ec48127_4810_1_210) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_314 ec48127_4810_1_371) Bool.false :=
  fun (B K : Real) ↦ ec48127_4810_1_441 B K (ec48127_4810_1_216 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_137 B K) ec48127_4810_1_210) ec48127_4810_1_314 ec48127_4810_1_371 (ec48127_4810_1_431 B K ec48127_4810_1_220 (ec48127_4810_1_216 B K) (ec48127_4810_1_423 B K) (ec48127_4810_1_432 B K)) (ec48127_4810_1_439 B K (ec48127_4810_1_137 B K) ec48127_4810_1_210 ec48127_4810_1_298 ec48127_4810_1_251 (ec48127_4810_1_433 B K ec48127_4810_1_186 (ec48127_4810_1_137 B K) (ec48127_4810_1_396 B K) (ec48127_4810_1_460 B K)) (ec48127_4810_1_442 B K ec48127_4810_1_202 ec48127_4810_1_236 (nat_lit 1) (ec48127_4810_1_433 B K ec48127_4810_1_10 ec48127_4810_1_202 ec48127_4810_1_128 (ec48127_4810_1_469 B K))))

omit g in
theorem ec48127_4810_1_478 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_9 K) ec48127_4810_1_80) (Nat.add ec48127_4810_1_275 ec48127_4810_1_237) :=
  fun (B K : Real) ↦ ec48127_4810_1_439 B K (ec48127_4810_1_9 K) ec48127_4810_1_80 ec48127_4810_1_275 ec48127_4810_1_237 (ec48127_4810_1_433 B K ec48127_4810_1_125 (ec48127_4810_1_9 K) (ec48127_4810_1_346 B K) (ec48127_4810_1_464 B K)) (ec48127_4810_1_472 B K)

omit g in
theorem ec48127_4810_1_479 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_4810_1_342) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_438 B K ec48127_4810_1_342 Bool.false (nat_lit 819199) (ec48127_4810_1_476 B K H g)

omit g in
theorem ec48127_4810_1_480 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_345 ec48127_4810_1_372) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_345 ec48127_4810_1_372 Bool.false Bool.false (ec48127_4810_1_479 B K H g)

omit g in
theorem ec48127_4810_1_481 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_296 ec48127_4810_1_383) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4810_1_434 B K) (ec48127_4810_1_137 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_21 K) (ec48127_4810_1_13 B)) ec48127_4810_1_296 ec48127_4810_1_383 (ec48127_4810_1_431 B K ec48127_4810_1_186 (ec48127_4810_1_137 B K) (ec48127_4810_1_396 B K) (ec48127_4810_1_460 B K)) (ec48127_4810_1_439 B K (ec48127_4810_1_21 K) (ec48127_4810_1_13 B) ec48127_4810_1_303 ec48127_4810_1_307 (ec48127_4810_1_433 B K ec48127_4810_1_188 (ec48127_4810_1_21 K) (ec48127_4810_1_405 B K) (ec48127_4810_1_459 B K)) (ec48127_4810_1_433 B K ec48127_4810_1_201 (ec48127_4810_1_13 B) (ec48127_4810_1_414 B K) (ec48127_4810_1_456 B K))) ((ec48127_4810_1_27 B K).2.2.2.2.2.2.2.2.2.2.1 ((ec48127_4810_1_27 B K).1 (ec48127_4810_1_458 B K H g) (ec48127_4810_1_457 B K H g)))

omit g in
theorem ec48127_4810_1_482 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_4810_1_80) (Nat.add ec48127_4810_1_254 ec48127_4810_1_237) :=
  fun (B K : Real) ↦ ec48127_4810_1_439 B K K ec48127_4810_1_80 ec48127_4810_1_254 ec48127_4810_1_237 (ec48127_4810_1_468 B K) (ec48127_4810_1_472 B K)

omit g in
theorem ec48127_4810_1_483 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_4810_1_402) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_438 B K ec48127_4810_1_402 Bool.false (nat_lit 53687091199) (ec48127_4810_1_481 B K H g)

omit g in
theorem ec48127_4810_1_484 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_434 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_4810_1_80) (Nat.add ec48127_4810_1_248 ec48127_4810_1_237) :=
  fun (B K : Real) ↦ ec48127_4810_1_439 B K B ec48127_4810_1_80 ec48127_4810_1_248 ec48127_4810_1_237 (ec48127_4810_1_433 B K ec48127_4810_1_47 B ec48127_4810_1_262 (ec48127_4810_1_467 B K)) (ec48127_4810_1_472 B K)

omit g in
theorem ec48127_4810_1_485 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec48127_4810_1_50 K) (ec48127_4810_1_129 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_315 ec48127_4810_1_348) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K (ec48127_4810_1_50 K) (ec48127_4810_1_129 K) ec48127_4810_1_315 ec48127_4810_1_348 (ec48127_4810_1_440 B K (ec48127_4810_1_25 K) ec48127_4810_1_309 (nat_lit 65536) (ec48127_4810_1_431 B K ec48127_4810_1_211 (ec48127_4810_1_25 K) (ec48127_4810_1_416 B K) (ec48127_4810_1_455 B K))) (ec48127_4810_1_474 B K)

omit g in
theorem ec48127_4810_1_487 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT ec48127_4810_1_204 ec48127_4810_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_246 ec48127_4810_1_238) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K ec48127_4810_1_204 ec48127_4810_1_74 ec48127_4810_1_246 ec48127_4810_1_238 (ec48127_4810_1_440 B K ec48127_4810_1_202 ec48127_4810_1_234 (nat_lit 100) (ec48127_4810_1_431 B K ec48127_4810_1_10 ec48127_4810_1_202 ec48127_4810_1_128 (ec48127_4810_1_469 B K))) (ec48127_4810_1_448 B K (nat_lit 70) (ec48127_4810_1_471 B K))

omit g in
theorem ec48127_4810_1_488 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_246 ec48127_4810_1_238) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_487 B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_4810_1_490 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 536870911)) ec48127_4810_1_339) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_438 B K ec48127_4810_1_339 Bool.true (nat_lit 536870911) (ec48127_4810_1_488 B K)

omit g in
theorem ec48127_4810_1_491 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_13 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_4810_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_310 ec48127_4810_1_337) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_13 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_4810_1_80) ec48127_4810_1_310 ec48127_4810_1_337 (ec48127_4810_1_440 B K (ec48127_4810_1_13 B) ec48127_4810_1_306 (nat_lit 65536) (ec48127_4810_1_431 B K ec48127_4810_1_201 (ec48127_4810_1_13 B) (ec48127_4810_1_414 B K) (ec48127_4810_1_456 B K))) (ec48127_4810_1_484 B K)

omit g in
theorem ec48127_4810_1_492 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_21 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_4810_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_305 ec48127_4810_1_340) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_21 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_4810_1_80) ec48127_4810_1_305 ec48127_4810_1_340 (ec48127_4810_1_440 B K (ec48127_4810_1_21 K) ec48127_4810_1_302 (nat_lit 65536) (ec48127_4810_1_431 B K ec48127_4810_1_188 (ec48127_4810_1_21 K) (ec48127_4810_1_405 B K) (ec48127_4810_1_459 B K))) (ec48127_4810_1_482 B K)

omit g in
theorem ec48127_4810_1_493 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec48127_4810_1_65 K) (ec48127_4810_1_157 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_290 ec48127_4810_1_344) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_437 B K (ec48127_4810_1_65 K) (ec48127_4810_1_157 K) ec48127_4810_1_290 ec48127_4810_1_344 (ec48127_4810_1_440 B K (ec48127_4810_1_40 K) ec48127_4810_1_288 (nat_lit 65536) (ec48127_4810_1_431 B K ec48127_4810_1_162 (ec48127_4810_1_40 K) (ec48127_4810_1_376 B K) (ec48127_4810_1_463 B K))) (ec48127_4810_1_478 B K)

omit g in
theorem ec48127_4810_1_495 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_377 ec48127_4810_1_378) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec48127_4810_1_435 B K ec48127_4810_1_377 ec48127_4810_1_378 Bool.false Bool.false (ec48127_4810_1_438 B K ec48127_4810_1_373 Bool.false (nat_lit 3518437208883199) (ec48127_4810_1_436 B K (Real.exp K) (ec48127_4810_1_40 K) ec48127_4810_1_291 ec48127_4810_1_285 (ec48127_4810_1_431 B K ec48127_4810_1_177 (Real.exp K) (ec48127_4810_1_386 B K) (ec48127_4810_1_461 B K)) (ec48127_4810_1_433 B K ec48127_4810_1_162 (ec48127_4810_1_40 K) (ec48127_4810_1_376 B K) (ec48127_4810_1_463 B K)) (ec48127_4810_1_22 K))) (ec48127_4810_1_438 B K ec48127_4810_1_375 Bool.false (nat_lit 1638399) (ec48127_4810_1_436 B K K (ec48127_4810_1_25 K) ec48127_4810_1_255 ec48127_4810_1_311 (ec48127_4810_1_431 B K ec48127_4810_1_68 K (ec48127_4810_1_299 B) (ec48127_4810_1_466 B K)) (ec48127_4810_1_433 B K ec48127_4810_1_211 (ec48127_4810_1_25 K) (ec48127_4810_1_416 B K) (ec48127_4810_1_455 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2))

omit g in
theorem ec48127_4810_1_502 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_235 ec48127_4810_1_289) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_473 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (Real.exp K) ec48127_4810_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp K) ec48127_4810_1_87) (ec48127_4810_1_25 K) ec48127_4810_1_242 (ec48127_4810_1_30 (nat_lit 64) (Real.exp K) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K) (Nat.add ec48127_4810_1_322 ec48127_4810_1_304) ec48127_4810_1_242 (ec48127_4810_1_25 K) (Nat.add ec48127_4810_1_178 ec48127_4810_1_194) (ec48127_4810_1_122 ec48127_4810_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_350 K) ec48127_4810_1_76 ec48127_4810_1_212 ec48127_4810_1_178 ec48127_4810_1_194 (ec48127_4810_1_353 K ec48127_4810_1_32 ec48127_4810_1_76 (ec48127_4810_1_197 K) (ec48127_4810_1_420 K)) (ec48127_4810_1_360 K ec48127_4810_1_202 ec48127_4810_1_185 (nat_lit 64) (ec48127_4810_1_353 K ec48127_4810_1_58 ec48127_4810_1_202 (ec48127_4810_1_257 K) (ec48127_4810_1_351 K)))) (ec48127_4810_1_352 K ec48127_4810_1_16 (ec48127_4810_1_25 K) ec48127_4810_1_139 (ec48127_4810_1_443 K)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec48127_4810_1_356 K ec48127_4810_1_322 ec48127_4810_1_304 Bool.true Bool.true (ec48127_4810_1_356 K ec48127_4810_1_198 ec48127_4810_1_258 Bool.false Bool.true (ec48127_4810_1_361 K ec48127_4810_1_184 Bool.false (nat_lit 9) (ec48127_4810_1_355 K ec48127_4810_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_179 (nat_lit 0) (ec48127_4810_1_352 K ec48127_4810_1_32 ec48127_4810_1_76 (ec48127_4810_1_197 K) (ec48127_4810_1_420 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_4810_1_350 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48127_4810_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec48127_4810_1_361 K ec48127_4810_1_250 Bool.true (nat_lit 63) (ec48127_4810_1_357 K ec48127_4810_1_208 ec48127_4810_1_91 ec48127_4810_1_193 ec48127_4810_1_174 (ec48127_4810_1_359 K ec48127_4810_1_202 ec48127_4810_1_187 (nat_lit 10) (ec48127_4810_1_352 K ec48127_4810_1_58 ec48127_4810_1_202 (ec48127_4810_1_257 K) (ec48127_4810_1_351 K))) (ec48127_4810_1_360 K ec48127_4810_1_53 ec48127_4810_1_134 (nat_lit 7) (ec48127_4810_1_452 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263 (Nat.add ec48127_4810_1_136 ec48127_4810_1_103) ec48127_4810_1_208 ec48127_4810_1_91 (Nat.mul (nat_lit 10) ec48127_4810_1_112) (Nat.mul (nat_lit 7) ec48127_4810_1_59) (ec48127_4810_1_300 ec48127_4810_1_202 ec48127_4810_1_112 (nat_lit 10) (ec48127_4810_1_294 ec48127_4810_1_14 ec48127_4810_1_202 ec48127_4810_1_153 ec48127_4810_1_293)) (ec48127_4810_1_297 ec48127_4810_1_53 ec48127_4810_1_59 (nat_lit 7) (ec48127_4810_1_295 (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_4810_1_394)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_4810_1_292 ec48127_4810_1_204 ec48127_4810_1_74 ec48127_4810_1_136 ec48127_4810_1_103 (ec48127_4810_1_297 ec48127_4810_1_202 ec48127_4810_1_115 (nat_lit 100) (ec48127_4810_1_295 ec48127_4810_1_14 ec48127_4810_1_202 ec48127_4810_1_153 ec48127_4810_1_293)) (ec48127_4810_1_300 ec48127_4810_1_53 ec48127_4810_1_69 (nat_lit 70) (ec48127_4810_1_294 (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_4810_1_394)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec48127_4810_1_356 K ec48127_4810_1_233 ec48127_4810_1_180 Bool.false Bool.true (ec48127_4810_1_361 K ec48127_4810_1_225 Bool.false (nat_lit 9) (ec48127_4810_1_355 K ec48127_4810_1_88 (ec48127_4810_1_25 K) ec48127_4810_1_173 ec48127_4810_1_170 (ec48127_4810_1_359 K ec48127_4810_1_53 ec48127_4810_1_154 (nat_lit 10000000000) (ec48127_4810_1_352 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_4810_1_449 K))) (ec48127_4810_1_353 K ec48127_4810_1_16 (ec48127_4810_1_25 K) ec48127_4810_1_139 (ec48127_4810_1_443 K)) (ec48127_4810_1_417 B K H g))) (ec48127_4810_1_361 K ec48127_4810_1_171 Bool.true (nat_lit 99999999551) (ec48127_4810_1_357 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_53 (nat_lit 0) ec48127_4810_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4810_1_350 K)) (ec48127_4810_1_452 K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

omit g in
theorem ec48127_4810_1_505 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 3518437208883174)) ec48127_4810_1_347) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_438 B K ec48127_4810_1_347 Bool.true (nat_lit 3518437208883174) (ec48127_4810_1_502 B K H g)

omit g in
theorem ec48127_4810_1_506 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_362 ec48127_4810_1_401) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_362 ec48127_4810_1_401 Bool.true Bool.false (ec48127_4810_1_505 B K H g)

omit g in
theorem ec48127_4810_1_507 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_252 ec48127_4810_1_341) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec48127_4810_1_435 B K ec48127_4810_1_252 ec48127_4810_1_341 Bool.true Bool.true (ec48127_4810_1_438 B K ec48127_4810_1_239 Bool.true (nat_lit 64903710731684884131732610440232959) (ec48127_4810_1_437 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_53 (nat_lit 0) ec48127_4810_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4810_1_434 B K)) (ec48127_4810_1_471 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec48127_4810_1_490 B K)

omit g in
theorem ec48127_4810_1_508 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_345 ec48127_4810_1_372) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_480 B K H g (ec48127_4810_1_438 B K ec48127_4810_1_358 Bool.false (nat_lit 53687091199) (ec48127_4810_1_436 B K (ec48127_4810_1_9 K) (ec48127_4810_1_54 K) ec48127_4810_1_276 ec48127_4810_1_260 (ec48127_4810_1_431 B K ec48127_4810_1_125 (ec48127_4810_1_9 K) (ec48127_4810_1_346 B K) (ec48127_4810_1_464 B K)) (ec48127_4810_1_433 B K ec48127_4810_1_117 (ec48127_4810_1_54 K) (ec48127_4810_1_319 B K) (ec48127_4810_1_465 B K)) (ec48127_4810_1_29 K)))

omit g in
theorem ec48127_4810_1_509 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_404 ec48127_4810_1_413) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_404 ec48127_4810_1_413 Bool.false Bool.false (ec48127_4810_1_508 B K H g)

omit g in
theorem ec48127_4810_1_513 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_404 ec48127_4810_1_413) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_509 B K H g (ec48127_4810_1_495 B K)

omit g in
theorem ec48127_4810_1_519 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_41 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_397 B K

omit g in
theorem ec48127_4810_1_521 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ ec48127_4810_1_438 B K

omit g in
theorem ec48127_4810_1_522 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_244 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_244 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_244 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_249 B K

omit g in
theorem ec48127_4810_1_523 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) ec48127_4810_1_45 (ec48127_4810_1_271 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_412 B K

omit g in
theorem ec48127_4810_1_524 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) ec48127_4810_1_36 (ec48127_4810_1_265 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_411 B K

omit g in
theorem ec48127_4810_1_525 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_73 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_333 B K

omit g in
theorem ec48127_4810_1_526 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) ec48127_4810_1_53 ec48127_4810_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_4810_1_53) (Nat.mul n ec48127_4810_1_111) :=
  fun (B K : Real) ↦ ec48127_4810_1_381 B K

omit g in
theorem ec48127_4810_1_528 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec48127_4810_1_435 B K

omit g in
theorem ec48127_4810_1_531 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) (ec48127_4810_1_109 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_64 ec48127_4810_1_36) :=
  fun (B K : Real) ↦ ec48127_4810_1_410 B K

omit g in
theorem ec48127_4810_1_533 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_366 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_369 B K

omit g in
theorem ec48127_4810_1_534 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) ec48127_4810_1_70 (ec48127_4810_1_343 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_364 B K

omit g in
theorem ec48127_4810_1_535 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_41 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_243 B K

omit g in
theorem ec48127_4810_1_536 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) ec48127_4810_1_0 ec48127_4810_1_141 :=
  fun (B K : Real) ↦ ec48127_4810_1_427 B K

omit g in
theorem ec48127_4810_1_539 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_64 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_330 B K

omit g in
theorem ec48127_4810_1_543 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_70 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_368 B K

omit g in
theorem ec48127_4810_1_544 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_70 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_363 B K

omit g in
theorem ec48127_4810_1_545 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_4810_1_366 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ ec48127_4810_1_370 B K

omit g in
theorem ec48127_4810_1_546 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) ec48127_4810_1_46 (ec48127_4810_1_282 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_421 B K

omit g in
theorem ec48127_4810_1_547 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_73 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_329 B K

omit g in
theorem ec48127_4810_1_549 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) ec48127_4810_1_73 (ec48127_4810_1_317 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_334 B K

omit g in
theorem ec48127_4810_1_550 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) ec48127_4810_1_41 (ec48127_4810_1_219 B K) :=
  fun (B K : Real) ↦ ec48127_4810_1_245 B K

omit g in
theorem ec48127_5092_1_46 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.fin B K H a))) B :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.card B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_116

omit g in
@[reducible] noncomputable def ec48127_5092_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_116

omit g in
theorem ec48127_5092_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec48127_5092_1_116

omit g in
@[reducible] noncomputable def ec48127_5092_1_181 :
    Nat :=
  ec48127_5092_1_157 (nat_lit 1)

omit g in
theorem ec48127_5092_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec48127_5092_1_116

omit g in
theorem ec48127_5092_1_200 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec48127_5092_1_116 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec48127_5092_1_116

omit g in
theorem ec48127_5092_1_203 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec48127_5092_1_116

omit g in
theorem ec48127_5092_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 s ec48127_5092_1_116 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec48127_5092_1_116

omit g in
theorem ec48127_5092_1_207 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_212 :
    Nat :=
  ec48127_5092_1_158 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_239 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_5092_1_181

omit g in
@[reducible] noncomputable def ec48127_5092_1_249 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_5092_1_212

omit g in
@[reducible] noncomputable def ec48127_5092_1_278 :
    Nat :=
  ec48127_5092_1_157 ec48127_5092_1_16

omit g in
@[reducible] noncomputable def ec48127_5092_1_279 :
    Nat :=
  ec48127_5092_1_158 ec48127_5092_1_16

omit g in
theorem ec48127_5092_1_290 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec48127_5092_1_263 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec48127_5092_1_263 B K H a)).1

omit g in
@[reducible] noncomputable def ec48127_5092_1_297 :
    Nat :=
  ec48127_5092_1_157 ec48127_5092_1_56

omit g in
@[reducible] noncomputable def ec48127_5092_1_322 :
    Nat :=
  ec48127_5092_1_158 ec48127_5092_1_56

omit g in
@[reducible] noncomputable def ec48127_5092_1_326 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_5092_1_278

omit g in
@[reducible] noncomputable def ec48127_5092_1_342 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_5092_1_322

omit g in
@[reducible] noncomputable def ec48127_5092_1_409 :
    Nat :=
  Nat.add ec48127_5092_1_297 ec48127_5092_1_279

omit g in
@[reducible] noncomputable def ec48127_5092_1_419 :
    Nat :=
  Nat.add ec48127_5092_1_239 ec48127_5092_1_342

omit g in
@[reducible] noncomputable def ec48127_5092_1_423 :
    Nat :=
  ec48127_5092_1_28 ec48127_5092_1_409

omit g in
@[reducible] noncomputable def ec48127_5092_1_595 :
    Nat :=
  Nat.add ec48127_5092_1_419 ec48127_5092_1_423

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TupleEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding finite tuples

Assuming `Packing` (which follows on the appropriate sorts from generic list
tools), we can pack external tuples as internal functions on the naturals
with the expected values at the corresponding indices. We show that square
arrays encoded like this have the expected determinant, using the alternating
property.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {A : Fam C}

variable [M.Basic]

theorem idx_lt (i : I) : idx M e i < d := Nat.cast_lt.mpr (e i).isLt

open Function

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end


