-- Prove2me | Definitions.hex_db.hex_d7.Def_OAIQ844VE115
-- name    : OAIQ844VE115
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:30:21.153578+00:00
-- url     : https://prove2.me/theorems/dbd7a3a9-d696-57da-a08a-ce26994344a4
-- title:
--   Definitions bundle OAIQ844VE115 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 326 declarations of OpenAI's Lean: 176 definitions and 150 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_645`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_252`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_253`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_263`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_287`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_316`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_325` and 136 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_DerivativeIdealFiltration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealFiltration.lean), [`EffectiveVojta_Jacobian_GluingSeed`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingSeed.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`Vojta_Geometry_JetCounting_DimensionEstimate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/DimensionEstimate.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE080`, `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE087`, `OAIQ844VE088`, `OAIQ844VE089`, `OAIQ844VE090` and `OAIQ844VE096` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE130`, `OAIQ844VE132` and `OAIQ844VE135`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d5.hex_7a.Def_OAIQ844VE080
import Definitions.hex_52.hex_cb.Def_OAIQ844VE085
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_be.hex_e7.Def_OAIQ844VE087
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_1c.hex_24.Def_OAIQ844VE089
import Definitions.hex_87.hex_e1.Def_OAIQ844VE090
import Definitions.hex_bb.hex_34.Def_OAIQ844VE096

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealFiltration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filtration by certified membership in a derivative ideal

Fix a polynomial `F` and generate an ideal by selected invariant derivatives
of `F`. At degree bound `d`, index `r` and Frobenius power `q`, we require
that for every multi-index `m` of weight below `r`, the polynomial
`(invDeriv p m f) ^ q` belong to the ideal with multiplier degrees at most `q * d`.

Certificates compose under products and determinants. Differentiation lowers
the index by the derivative weight, and taking a Frobenius root replaces
`q` by `p * q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {F f g : WP σ s K} {d d' r r' : ℝ} {e : ℕ}

namespace DerivativeCertificate

/-! ## Products and determinants -/

variable [CharP K p]

/-! ## Differentiation and root -/

/-- Differentiation lowers the index while preserving the bound on multiplier degrees. -/
theorem derivative (hf : DerivativeCertificate p F e d r f) (n : σ × Fin s →₀ ℕ) :
    DerivativeCertificate p F e d (r - Finsupp.weight (wt p) n) (invDeriv p n f) := by
  refine ⟨hf.deg_deriv n, fun m hm => ?_⟩
  rw [compose, sum_pow_char_pow]
  refine IdealRep.sum fun t _ => ?_
  by_cases h : Finsupp.weight (wt p) t < r
  · rw [Algebra.smul_def, mul_pow, ← map_pow, algebraMap_eq]
    exact (hf.rep t h).C_mul _
  · -- The coefficient vanishes when the index is too large.
    have hz : coeff m (invDeriv p n (monomial t (1 : K))) = 0 :=
      ((Low.monomial (not_lt.mp h)).invDeriv n).coeff_eq_zero hm
    rw [hz, zero_smul,
      zero_pow (pow_ne_zero e (Fact.out (p := p.Prime)).ne_zero)]
    exact IdealRep.zero

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingSeed
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input to the single-target gluing construction

A large counterexample gives an integer label `z₀` at height scale `H`, with a
subtuple avoiding small equations and small labels lifting the target. For each
finite set of such labels and arbitrarily large primes, a nonzero polynomial
of low degree in the Witt coordinates of that subtuple satisfies a jet condition.

After multiplication by a base-slot factor, each invariant derivative of low weight
has two representatives on the given jets. One has small degree relative to the size
of a label entry at the target. The other contains the corresponding large factor.

`SingleTargetGluing` reduces `NoSeed` to the impossibility of jet agreement
with positive degree gain and nonzero value at the target.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

/-- There can be no seed with sufficiently strong parameters.
Importantly, the required degree in `avoid` does not depend on `c`. -/
def NoSeed : Prop :=
  ∀ A c κ H : ℝ, 10 ^ 10 ≤ A → 1 ≤ c → 0 ≤ κ →
    κ ≤ 1 / exp^[60] (A + c) → exp^[60] (A + c) ≤ H →
    ¬ Seed A (exp^[3] A) κ H c

end OAI.NumberTheory.EffectiveVojta.Jacobian
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_DimensionEstimate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

variable {n : ℕ}

variable {α b : ℝ} {L : ℕ}

lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
theorem ec76064_1669_1_610 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_52) ec76064_1669_1_190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1669_1_52)) (Nat.mul n ec76064_1669_1_190) :=
  ec76064_1669_1_540 ec76064_1669_1_52 ec76064_1669_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_645 :
    Nat :=
  Nat.add ec76064_1669_1_393 ec76064_1669_1_490

omit [Fintype I] in
theorem ec76064_1669_1_713 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 ec76064_1669_1_83 ec76064_1669_1_366 :=
  ec76064_1669_1_518 ec76064_1669_1_83 ec76064_1669_1_25 ec76064_1669_1_366 ec76064_1669_1_513

omit [Fintype I] in
theorem ec76064_1669_1_739 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 ec76064_1669_1_41 ec76064_1669_1_290 :=
  ec76064_1669_1_518 ec76064_1669_1_41 ec76064_1669_1_26 ec76064_1669_1_290 ec76064_1669_1_713

omit [Fintype I] in
theorem ec76064_1669_1_759 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 ec76064_1669_1_13 ec76064_1669_1_167 :=
  ec76064_1669_1_518 ec76064_1669_1_13 ec76064_1669_1_29 ec76064_1669_1_167 ec76064_1669_1_739

omit [Fintype I] in
theorem ec76064_1669_1_780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_133 (nat_lit 1)) :=
  ec76064_1669_1_520 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec76064_1669_1_759

omit [Fintype I] in
theorem ec76064_1669_1_847 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_556 ec76064_1669_1_333 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_556 (Nat.add ec76064_1669_1_356 ec76064_1669_1_333) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_556 ec76064_1669_1_356 ec76064_1669_1_333 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_556 ec76064_1669_1_90 ec76064_1669_1_54 ec76064_1669_1_233 ec76064_1669_1_247 (ec76064_1669_1_565 ec76064_1669_1_52 ec76064_1669_1_192 (nat_lit 1173) (ec76064_1669_1_548 ec76064_1669_1_23 ec76064_1669_1_52 ec76064_1669_1_332 ec76064_1669_1_718)) (ec76064_1669_1_566 ec76064_1669_1_29 ec76064_1669_1_228 (nat_lit 512) (ec76064_1669_1_557 ec76064_1669_1_47 ec76064_1669_1_29 ec76064_1669_1_415 ec76064_1669_1_560)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 (Nat.add ec76064_1669_1_402 ec76064_1669_1_645) ec76064_1669_1_90 ec76064_1669_1_54 (Nat.mul (nat_lit 1173) ec76064_1669_1_172) (Nat.mul (nat_lit 512) ec76064_1669_1_230) (ec76064_1669_1_534 ec76064_1669_1_52 ec76064_1669_1_172 (nat_lit 1173) (ec76064_1669_1_512 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec76064_1669_1_759)) (ec76064_1669_1_540 ec76064_1669_1_29 ec76064_1669_1_230 (nat_lit 512) (ec76064_1669_1_520 ec76064_1669_1_13 ec76064_1669_1_29 ec76064_1669_1_167 ec76064_1669_1_739)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_532 ec76064_1669_1_402 ec76064_1669_1_645 Bool.true Bool.true (ec76064_1669_1_535 ec76064_1669_1_388 Bool.true (nat_lit 12799) (ec76064_1669_1_528 ec76064_1669_1_95 ec76064_1669_1_57 ec76064_1669_1_220 ec76064_1669_1_279 (ec76064_1669_1_610 (nat_lit 69) ec76064_1669_1_780) (ec76064_1669_1_534 ec76064_1669_1_25 ec76064_1669_1_265 (nat_lit 100) (ec76064_1669_1_512 ec76064_1669_1_83 ec76064_1669_1_25 ec76064_1669_1_366 ec76064_1669_1_513)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 (Nat.add ec76064_1669_1_328 ec76064_1669_1_347) ec76064_1669_1_95 ec76064_1669_1_57 (Nat.mul (nat_lit 69) ec76064_1669_1_114) (Nat.mul (nat_lit 100) ec76064_1669_1_227) (ec76064_1669_1_563 ec76064_1669_1_52 ec76064_1669_1_114 (nat_lit 69) (ec76064_1669_1_559 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec76064_1669_1_748)) (ec76064_1669_1_562 ec76064_1669_1_25 ec76064_1669_1_227 (nat_lit 100) (ec76064_1669_1_553 ec76064_1669_1_36 ec76064_1669_1_25 ec76064_1669_1_412 ec76064_1669_1_551)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_546 ec76064_1669_1_328 ec76064_1669_1_347 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_546 ec76064_1669_1_95 ec76064_1669_1_313 ec76064_1669_1_176 ec76064_1669_1_217 (ec76064_1669_1_562 ec76064_1669_1_52 ec76064_1669_1_137 (nat_lit 69) (ec76064_1669_1_553 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec76064_1669_1_748)) (ec76064_1669_1_563 ec76064_1669_1_296 ec76064_1669_1_175 (nat_lit 100) (ec76064_1669_1_559 ec76064_1669_1_11 ec76064_1669_1_296 ec76064_1669_1_179 ec76064_1669_1_720)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_546 ec76064_1669_1_327 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1669_1_546 ec76064_1669_1_296 ec76064_1669_1_25 ec76064_1669_1_185 ec76064_1669_1_236 (ec76064_1669_1_553 ec76064_1669_1_11 ec76064_1669_1_296 ec76064_1669_1_179 ec76064_1669_1_720) (ec76064_1669_1_559 ec76064_1669_1_36 ec76064_1669_1_25 ec76064_1669_1_412 ec76064_1669_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec76064_1669_1_532 ec76064_1669_1_393 ec76064_1669_1_490 Bool.true Bool.false (ec76064_1669_1_535 ec76064_1669_1_373 Bool.true (nat_lit 99) (ec76064_1669_1_528 ec76064_1669_1_91 ec76064_1669_1_64 ec76064_1669_1_207 ec76064_1669_1_268 (ec76064_1669_1_610 (nat_lit 20493) ec76064_1669_1_780) (ec76064_1669_1_534 ec76064_1669_1_26 ec76064_1669_1_254 (nat_lit 12800) (ec76064_1669_1_512 ec76064_1669_1_41 ec76064_1669_1_26 ec76064_1669_1_290 ec76064_1669_1_713)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 (Nat.add ec76064_1669_1_348 ec76064_1669_1_375) ec76064_1669_1_91 ec76064_1669_1_64 (Nat.mul (nat_lit 20493) ec76064_1669_1_145) (Nat.mul (nat_lit 12800) ec76064_1669_1_213) (ec76064_1669_1_567 ec76064_1669_1_52 ec76064_1669_1_145 (nat_lit 20493) (ec76064_1669_1_545 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec76064_1669_1_747)) (ec76064_1669_1_561 ec76064_1669_1_26 ec76064_1669_1_213 (nat_lit 12800) (ec76064_1669_1_547 ec76064_1669_1_40 ec76064_1669_1_26 ec76064_1669_1_410 ec76064_1669_1_558)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_544 ec76064_1669_1_348 ec76064_1669_1_375 Bool.true Bool.false (ec76064_1669_1_564 ec76064_1669_1_320 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_544 ec76064_1669_1_95 ec76064_1669_1_313 ec76064_1669_1_187 ec76064_1669_1_206 (ec76064_1669_1_561 ec76064_1669_1_52 ec76064_1669_1_124 (nat_lit 69) (ec76064_1669_1_547 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec76064_1669_1_747)) (ec76064_1669_1_567 ec76064_1669_1_296 ec76064_1669_1_181 (nat_lit 100) (ec76064_1669_1_545 ec76064_1669_1_14 ec76064_1669_1_296 ec76064_1669_1_189 ec76064_1669_1_719)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec76064_1669_1_564 ec76064_1669_1_354 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1669_1_544 ec76064_1669_1_304 ec76064_1669_1_55 ec76064_1669_1_214 ec76064_1669_1_249 (ec76064_1669_1_561 ec76064_1669_1_296 ec76064_1669_1_193 (nat_lit 594) (ec76064_1669_1_547 ec76064_1669_1_14 ec76064_1669_1_296 ec76064_1669_1_189 ec76064_1669_1_719)) (ec76064_1669_1_567 ec76064_1669_1_26 ec76064_1669_1_239 (nat_lit 256) (ec76064_1669_1_545 ec76064_1669_1_40 ec76064_1669_1_26 ec76064_1669_1_410 ec76064_1669_1_558)) ec76064_1669_1_205)))))) (ec76064_1669_1_535 ec76064_1669_1_482 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1669_1_523 ec76064_1669_1_186 ec76064_1669_1_29 ec76064_1669_1_401 ec76064_1669_1_215 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec76064_1669_1_523 ec76064_1669_1_53 ec76064_1669_1_26 ec76064_1669_1_277 ec76064_1669_1_246 (ec76064_1669_1_540 ec76064_1669_1_25 ec76064_1669_1_269 (nat_lit 1) (ec76064_1669_1_520 ec76064_1669_1_83 ec76064_1669_1_25 ec76064_1669_1_366 ec76064_1669_1_513)) (ec76064_1669_1_520 ec76064_1669_1_41 ec76064_1669_1_26 ec76064_1669_1_290 ec76064_1669_1_713)) (ec76064_1669_1_512 ec76064_1669_1_13 ec76064_1669_1_29 ec76064_1669_1_167 ec76064_1669_1_739) ec76064_1669_1_203))))))

omit [Fintype I] in
theorem ec76064_1669_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_556 (Nat.add ec76064_1669_1_356 ec76064_1669_1_333) (Bool.or Bool.true Bool.false) :=
  ec76064_1669_1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_556 ec76064_1669_1_315 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1669_1_556 ec76064_1669_1_29 ec76064_1669_1_291 ec76064_1669_1_221 ec76064_1669_1_118 (ec76064_1669_1_548 ec76064_1669_1_47 ec76064_1669_1_29 ec76064_1669_1_415 ec76064_1669_1_560) (ec76064_1669_1_557 (nat_lit 1) ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec76064_1669_1_746) ec76064_1669_1_337))

omit [Fintype I] in
theorem ec76064_1669_1_858 :
    @LT.lt.{0} Real Real.instLT ec76064_1669_1_90 ec76064_1669_1_310 :=
  ec76064_1669_1_128 ec76064_1669_1_476 (Nat.add ec76064_1669_1_356 ec76064_1669_1_333) ec76064_1669_1_90 ec76064_1669_1_310 (Nat.mul (nat_lit 1173) ec76064_1669_1_166) (Nat.mul (nat_lit 512) ec76064_1669_1_115) (ec76064_1669_1_566 ec76064_1669_1_52 ec76064_1669_1_166 (nat_lit 1173) (ec76064_1669_1_557 ec76064_1669_1_23 ec76064_1669_1_52 ec76064_1669_1_332 ec76064_1669_1_718)) (ec76064_1669_1_565 ec76064_1669_1_291 ec76064_1669_1_115 (nat_lit 512) (ec76064_1669_1_548 (nat_lit 1) ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec76064_1669_1_746)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec76064_1669_1_850

omit [Fintype I] in
theorem ec76064_1669_1_867 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_531 B) (Nat.add ec76064_1669_1_168 ec76064_1669_1_231) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_531 B) ec76064_1669_1_90 ec76064_1669_1_310 ec76064_1669_1_168 ec76064_1669_1_231 (ec76064_1669_1_555 B ec76064_1669_1_52 ec76064_1669_1_115 (nat_lit 1173) (ec76064_1669_1_530 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec76064_1669_1_743 B))) (ec76064_1669_1_541 B ec76064_1669_1_291 ec76064_1669_1_166 (nat_lit 512) (ec76064_1669_1_529 B ec76064_1669_1_23 ec76064_1669_1_291 ec76064_1669_1_169 (ec76064_1669_1_716 B))) ec76064_1669_1_858

omit [Fintype I] in
theorem ec76064_1669_1_869 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_531 B) ec76064_1669_1_344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_531 B) (Nat.add ec76064_1669_1_331 ec76064_1669_1_344) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_531 B) ec76064_1669_1_331 ec76064_1669_1_344 Bool.true Bool.false (ec76064_1669_1_867 B)

omit [Fintype I] in
theorem ec76064_1669_1_881 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_531 B) (Nat.add ec76064_1669_1_331 ec76064_1669_1_344) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_869 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1669_1_531 B) ec76064_1669_1_325 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_531 B) ec76064_1669_1_291 (ec76064_1669_1_15 B) ec76064_1669_1_192 ec76064_1669_1_228 (ec76064_1669_1_530 B ec76064_1669_1_23 ec76064_1669_1_291 ec76064_1669_1_169 (ec76064_1669_1_716 B)) (ec76064_1669_1_529 B ec76064_1669_1_47 (ec76064_1669_1_15 B) ec76064_1669_1_414 (ec76064_1669_1_538 B)) (ec76064_1669_1_823 B hB)))

omit [Fintype I] in
theorem ec76064_1669_1_887 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1669_1_90 (ec76064_1669_1_51 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_128 (ec76064_1669_1_473 B) (Nat.add ec76064_1669_1_331 ec76064_1669_1_344) ec76064_1669_1_90 (ec76064_1669_1_51 B) (Nat.mul (nat_lit 1173) ec76064_1669_1_118) (Nat.mul (nat_lit 512) ec76064_1669_1_221) (ec76064_1669_1_541 B ec76064_1669_1_52 ec76064_1669_1_118 (nat_lit 1173) (ec76064_1669_1_529 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec76064_1669_1_743 B))) (ec76064_1669_1_555 B (ec76064_1669_1_15 B) ec76064_1669_1_221 (nat_lit 512) (ec76064_1669_1_530 B ec76064_1669_1_47 (ec76064_1669_1_15 B) ec76064_1669_1_414 (ec76064_1669_1_538 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_881 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_892 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) (Nat.add ec76064_1669_1_182 ec76064_1669_1_245) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_516 B) ec76064_1669_1_90 (ec76064_1669_1_51 B) ec76064_1669_1_182 ec76064_1669_1_245 (ec76064_1669_1_537 B ec76064_1669_1_52 ec76064_1669_1_138 (nat_lit 1173) (ec76064_1669_1_527 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec76064_1669_1_742 B))) (ec76064_1669_1_536 B (ec76064_1669_1_15 B) ec76064_1669_1_225 (nat_lit 512) (ec76064_1669_1_519 B ec76064_1669_1_37 (ec76064_1669_1_15 B) (ec76064_1669_1_404 B) (ec76064_1669_1_515 B))) (ec76064_1669_1_887 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_893 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) (Nat.mul (Nat.succ (nat_lit 7)) ec76064_1669_1_338) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_533 B ec76064_1669_1_338 Bool.true (nat_lit 7) (ec76064_1669_1_892 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_894 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) ec76064_1669_1_359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) (Nat.add ec76064_1669_1_357 ec76064_1669_1_359) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_516 B) ec76064_1669_1_357 ec76064_1669_1_359 Bool.true Bool.false (ec76064_1669_1_893 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_900 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) (Nat.add ec76064_1669_1_357 ec76064_1669_1_359) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_894 B hB (ec76064_1669_1_533 B ec76064_1669_1_343 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1669_1_516 B) (ec76064_1669_1_49 B) (ec76064_1669_1_289 B) ec76064_1669_1_250 ec76064_1669_1_188 (ec76064_1669_1_537 B (ec76064_1669_1_15 B) ec76064_1669_1_219 (nat_lit 8) (ec76064_1669_1_527 B ec76064_1669_1_37 (ec76064_1669_1_15 B) (ec76064_1669_1_404 B) (ec76064_1669_1_515 B))) (ec76064_1669_1_519 B ec76064_1669_1_16 (ec76064_1669_1_289 B) ec76064_1669_1_164 (ec76064_1669_1_715 B)) (ec76064_1669_1_204 B)))

omit [Fintype I] in
theorem ec76064_1669_1_902 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1669_1_90 (ec76064_1669_1_301 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) (Nat.add ec76064_1669_1_357 ec76064_1669_1_359) ec76064_1669_1_90 (ec76064_1669_1_301 B) (Nat.mul (nat_lit 1173) ec76064_1669_1_131) (Nat.mul (nat_lit 64) ec76064_1669_1_194) (ec76064_1669_1_536 B ec76064_1669_1_52 ec76064_1669_1_131 (nat_lit 1173) (ec76064_1669_1_519 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec76064_1669_1_742 B))) (ec76064_1669_1_537 B (ec76064_1669_1_289 B) ec76064_1669_1_194 (nat_lit 64) (ec76064_1669_1_527 B ec76064_1669_1_16 (ec76064_1669_1_289 B) ec76064_1669_1_164 (ec76064_1669_1_715 B))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_900 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_906 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add ec76064_1669_1_234 ec76064_1669_1_285) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_658 B ec76064_1669_1_90 (ec76064_1669_1_301 B) ec76064_1669_1_234 ec76064_1669_1_285 (ec76064_1669_1_655 B ec76064_1669_1_52 ec76064_1669_1_191 (nat_lit 1173) (ec76064_1669_1_652 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) (ec76064_1669_1_791 B))) (ec76064_1669_1_657 B (ec76064_1669_1_289 B) ec76064_1669_1_261 (nat_lit 64) (ec76064_1669_1_649 B ec76064_1669_1_67 (ec76064_1669_1_289 B) ec76064_1669_1_491 (ec76064_1669_1_653 B))) (ec76064_1669_1_902 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_907 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.mul (Nat.succ (nat_lit 9)) ec76064_1669_1_387) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_660 B ec76064_1669_1_387 Bool.true (nat_lit 9) (ec76064_1669_1_906 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_912 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) ec76064_1669_1_259 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add ec76064_1669_1_403 ec76064_1669_1_259) (Bool.or Bool.true Bool.true) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_654 B ec76064_1669_1_403 ec76064_1669_1_259 Bool.true Bool.true (ec76064_1669_1_907 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_913 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add ec76064_1669_1_403 ec76064_1669_1_259) (Bool.or Bool.true Bool.true) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_912 B hB (ec76064_1669_1_660 B ec76064_1669_1_211 Bool.true (nat_lit 81) (ec76064_1669_1_658 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 (nat_lit 0) ec76064_1669_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1669_1_651 B)) (ec76064_1669_1_793 B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec76064_1669_1_1032 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_570 ec76064_1669_1_665) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1031 L B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec76064_1669_1_271 B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules B ec76064_1669_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)

omit [Fintype I] in
theorem ec76064_1669_1_1033 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 74)) ec76064_1669_1_717) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_717 Bool.true (nat_lit 74) (ec76064_1669_1_1032 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1034 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_728 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_721 ec76064_1669_1_728) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_721 ec76064_1669_1_728 Bool.true Bool.false (ec76064_1669_1_1033 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_73

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_149 :
    Nat :=
  ec76064_1803_1_89 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_205 :
    Nat :=
  ec76064_1803_1_160 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_231 :
    Nat :=
  ec76064_1803_1_175 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_239 :
    Nat :=
  ec76064_1803_1_191 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_246 :
    Nat :=
  ec76064_1803_1_174 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_251 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_252 :
    Nat :=
  ec76064_1803_1_178 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_253 :
    Nat :=
  ec76064_1803_1_179 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_254 :
    Nat :=
  ec76064_1803_1_185 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_261 :
    Nat :=
  ec76064_1803_1_163 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_262 :
    Nat :=
  ec76064_1803_1_199 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_263 :
    Nat :=
  ec76064_1803_1_89 ec76064_1803_1_17

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_264 :
    Nat :=
  ec76064_1803_1_165 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_221

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_287 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_288 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_267

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_221

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_293 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_303 :
    Nat :=
  ec76064_1803_1_178 ec76064_1803_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_305 :
    Nat :=
  ec76064_1803_1_179 ec76064_1803_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_306 :
    Nat :=
  ec76064_1803_1_279 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_315 :
    Nat :=
  ec76064_1803_1_160 ec76064_1803_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_316 :
    Nat :=
  ec76064_1803_1_289 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_321 :
    Nat :=
  ec76064_1803_1_163 ec76064_1803_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_325 :
    Nat :=
  ec76064_1803_1_287 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_333 :
    Nat :=
  Nat.mul (nat_lit 963) ec76064_1803_1_261

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_335 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_263

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_337 :
    Nat :=
  ec76064_1803_1_165 ec76064_1803_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_341 :
    Nat :=
  ec76064_1803_1_174 ec76064_1803_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_349 :
    Nat :=
  ec76064_1803_1_175 ec76064_1803_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_351 :
    Nat :=
  ec76064_1803_1_293 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_352 :
    Nat :=
  Nat.mul (nat_lit 963) ec76064_1803_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_354 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_1803_1_239

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_355 :
    Nat :=
  ec76064_1803_1_288 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_361 :
    Nat :=
  ec76064_1803_1_191 ec76064_1803_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_367 :
    Nat :=
  ec76064_1803_1_295 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_369 :
    Nat :=
  ec76064_1803_1_292 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_371 :
    Nat :=
  Nat.mul (nat_lit 1525753) ec76064_1803_1_252

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_372 :
    Nat :=
  ec76064_1803_1_280 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_374 :
    Nat :=
  ec76064_1803_1_284 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_375 :
    Nat :=
  ec76064_1803_1_199 ec76064_1803_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_379 :
    Nat :=
  ec76064_1803_1_185 ec76064_1803_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_393 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 92233720368547758072)) ec76064_1803_1_251

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_397 :
    Nat :=
  ec76064_1803_1_163 ec76064_1803_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_398 :
    Nat :=
  ec76064_1803_1_295 ec76064_1803_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_403 :
    Nat :=
  ec76064_1803_1_178 ec76064_1803_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_404 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516153) ec76064_1803_1_379

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_408 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_409 :
    Nat :=
  ec76064_1803_1_289 ec76064_1803_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_411 :
    Nat :=
  ec76064_1803_1_160 ec76064_1803_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_412 :
    Nat :=
  ec76064_1803_1_174 ec76064_1803_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_415 :
    Nat :=
  ec76064_1803_1_293 ec76064_1803_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_416 :
    Nat :=
  ec76064_1803_1_280 ec76064_1803_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_418 :
    Nat :=
  ec76064_1803_1_199 ec76064_1803_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_419 :
    Nat :=
  ec76064_1803_1_284 ec76064_1803_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_422 :
    Nat :=
  Nat.mul (nat_lit 21) ec76064_1803_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_425 :
    Nat :=
  ec76064_1803_1_165 ec76064_1803_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_426 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_427 :
    Nat :=
  ec76064_1803_1_191 ec76064_1803_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_429 :
    Nat :=
  Nat.mul (nat_lit 1926) ec76064_1803_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_431 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_375

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_436 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1803_1_306

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_437 :
    Nat :=
  ec76064_1803_1_279 ec76064_1803_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_443 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec76064_1803_1_355

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_444 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_445 :
    Nat :=
  ec76064_1803_1_179 ec76064_1803_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_446 :
    Nat :=
  ec76064_1803_1_292 ec76064_1803_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_449 :
    Nat :=
  ec76064_1803_1_185 ec76064_1803_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_450 :
    Nat :=
  Nat.mul (nat_lit 1525753) ec76064_1803_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_452 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_372

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_453 :
    Nat :=
  ec76064_1803_1_175 ec76064_1803_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_457 :
    Nat :=
  ec76064_1803_1_287 ec76064_1803_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_461 :
    Nat :=
  ec76064_1803_1_288 ec76064_1803_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_464 :
    Nat :=
  ec76064_1803_1_288 ec76064_1803_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_465 :
    Nat :=
  Nat.add ec76064_1803_1_398 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_468 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_445

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_471 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_474 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_427

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_475 :
    Nat :=
  ec76064_1803_1_279 ec76064_1803_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_479 :
    Nat :=
  ec76064_1803_1_287 ec76064_1803_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_482 :
    Nat :=
  ec76064_1803_1_289 ec76064_1803_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_483 :
    Nat :=
  ec76064_1803_1_280 ec76064_1803_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_486 :
    Nat :=
  Nat.add ec76064_1803_1_419 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_489 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1803_1_397

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_490 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_1803_1_403

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_491 :
    Nat :=
  ec76064_1803_1_284 ec76064_1803_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_492 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_415

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_494 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_411

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_495 :
    Nat :=
  ec76064_1803_1_292 ec76064_1803_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_496 :
    Nat :=
  ec76064_1803_1_295 ec76064_1803_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_497 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_498 :
    Nat :=
  ec76064_1803_1_293 ec76064_1803_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8059)) ec76064_1803_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_501 :
    Nat :=
  ec76064_1803_1_279 ec76064_1803_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_504 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_491

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_506 :
    Nat :=
  ec76064_1803_1_284 ec76064_1803_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_507 :
    Nat :=
  ec76064_1803_1_280 ec76064_1803_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_508 :
    Nat :=
  Nat.mul (nat_lit 3) ec76064_1803_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_509 :
    Nat :=
  ec76064_1803_1_288 ec76064_1803_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_511 :
    Nat :=
  ec76064_1803_1_292 ec76064_1803_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_512 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_464

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_513 :
    Nat :=
  ec76064_1803_1_289 ec76064_1803_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_517 :
    Nat :=
  ec76064_1803_1_293 ec76064_1803_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_519 :
    Nat :=
  Nat.mul (nat_lit 64) ec76064_1803_1_479

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_523 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_496

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_524 :
    Nat :=
  ec76064_1803_1_287 ec76064_1803_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_527 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_486

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_529 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec76064_1803_1_465

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_530 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_534 :
    Nat :=
  Nat.mul (nat_lit 25) ec76064_1803_1_524

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_535 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_501

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_536 :
    Nat :=
  Nat.mul (nat_lit 17) ec76064_1803_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_540 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_511

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_580 :
    Nat :=
  Nat.add ec76064_1803_1_449 ec76064_1803_1_253

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_581 :
    Nat :=
  Nat.add ec76064_1803_1_361 ec76064_1803_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_582 :
    Nat :=
  Nat.add ec76064_1803_1_453 ec76064_1803_1_205

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_607 :
    Nat :=
  Nat.add ec76064_1803_1_352 ec76064_1803_1_431

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_612 :
    Nat :=
  Nat.add ec76064_1803_1_337 ec76064_1803_1_418

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_615 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_582

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_616 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_580

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_618 :
    Nat :=
  Nat.add ec76064_1803_1_371 ec76064_1803_1_474

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_623 :
    Nat :=
  Nat.add ec76064_1803_1_489 ec76064_1803_1_341

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_635 :
    Nat :=
  Nat.add ec76064_1803_1_333 ec76064_1803_1_471

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_639 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_612

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_647 :
    Nat :=
  Nat.add ec76064_1803_1_436 ec76064_1803_1_492

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_650 :
    Nat :=
  Nat.add ec76064_1803_1_404 ec76064_1803_1_468

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_654 :
    Nat :=
  Nat.add ec76064_1803_1_450 ec76064_1803_1_494

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_662 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_623

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_664 :
    Nat :=
  ec76064_1803_1_22 ec76064_1803_1_618

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_665 :
    Nat :=
  ec76064_1803_1_5 ec76064_1803_1_635

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_669 :
    Nat :=
  Nat.add ec76064_1803_1_504 ec76064_1803_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_674 :
    Nat :=
  Nat.add ec76064_1803_1_409 ec76064_1803_1_508

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_677 :
    Nat :=
  Nat.add ec76064_1803_1_523 ec76064_1803_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_689 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_647

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_690 :
    Nat :=
  Nat.add ec76064_1803_1_416 ec76064_1803_1_536

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_695 :
    Nat :=
  Nat.add ec76064_1803_1_535 ec76064_1803_1_422

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_696 :
    Nat :=
  Nat.add ec76064_1803_1_452 ec76064_1803_1_540

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_698 :
    Nat :=
  Nat.add ec76064_1803_1_498 ec76064_1803_1_517

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_700 :
    Nat :=
  Nat.add ec76064_1803_1_429 ec76064_1803_1_534

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_704 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec76064_1803_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_707 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec76064_1803_1_669

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_715 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16)) ec76064_1803_1_696

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_718 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_700

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_720 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_695

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_731 :
    Nat :=
  Nat.add ec76064_1803_1_490 ec76064_1803_1_581

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_743 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_731

omit [Fintype I] in
theorem ec76064_1803_1_748 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_128 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_750 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_752 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_753 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_128 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_764 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_751 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_766 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_751 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_777 :
    Nat :=
  Nat.add ec76064_1803_1_437 ec76064_1803_1_698

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_788 :
    Nat :=
  Nat.add ec76064_1803_1_690 ec76064_1803_1_495

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_789 :
    Nat :=
  Nat.add ec76064_1803_1_506 ec76064_1803_1_674

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_796 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec76064_1803_1_777

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_804 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_789

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_807 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_788

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_810 :
    Nat :=
  Nat.add ec76064_1803_1_529 ec76064_1803_1_704

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_812 :
    Nat :=
  Nat.add ec76064_1803_1_718 ec76064_1803_1_500

omit [Fintype I] in
theorem ec76064_1803_1_815 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) ec76064_1803_1_133 (ec76064_1803_1_771 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)

omit [Fintype I] in
theorem ec76064_1803_1_818 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_133 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)

omit [Fintype I] in
theorem ec76064_1803_1_822 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_133 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)

omit [Fintype I] in
theorem ec76064_1803_1_826 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)

omit [Fintype I] in
theorem ec76064_1803_1_838 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_835 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_835 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_835 B)

omit [Fintype I] in
theorem ec76064_1803_1_842 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_835 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_835 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_835 B)

omit [Fintype I] in
theorem ec76064_1803_1_848 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_835 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_835 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_835 B)

omit [Fintype I] in
theorem ec76064_1803_1_908 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 199962525716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 199962525716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_83 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_910 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_121 (ec76064_1803_1_824 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_911 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_157 (ec76064_1803_1_824 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_915 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_904 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_904 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_916 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_903 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_903 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_903 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_903 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_917 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_904 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_968 :
    Nat :=
  Nat.add ec76064_1803_1_689 ec76064_1803_1_796

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_985 :
    Nat :=
  Nat.add ec76064_1803_1_707 ec76064_1803_1_804

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_986 :
    Nat :=
  Nat.add ec76064_1803_1_715 ec76064_1803_1_807

omit [Fintype I] in
theorem ec76064_1803_1_989 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) ec76064_1803_1_242 (ec76064_1803_1_962 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)

omit [Fintype I] in
theorem ec76064_1803_1_990 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_242 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)

omit [Fintype I] in
theorem ec76064_1803_1_991 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)

omit [Fintype I] in
theorem ec76064_1803_1_992 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_242 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)

omit [Fintype I] in
theorem ec76064_1803_1_994 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_993 B)

omit [Fintype I] in
theorem ec76064_1803_1_995 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_993 B)

omit [Fintype I] in
theorem ec76064_1803_1_996 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_993 B)

omit [Fintype I] in
theorem ec76064_1803_1_997 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_993 B)

omit [Fintype I] in
theorem ec76064_1803_1_998 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_993 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_993 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_993 B)

omit [Fintype I] in
theorem ec76064_1803_1_1000 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987

omit [Fintype I] in
theorem ec76064_1803_1_1001 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 ec76064_1803_1_221 ec76064_1803_1_987 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987

omit [Fintype I] in
theorem ec76064_1803_1_1002 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987

omit [Fintype I] in
theorem ec76064_1803_1_1005 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987

omit [Fintype I] in
theorem ec76064_1803_1_1006 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_1003

omit [Fintype I] in
theorem ec76064_1803_1_1007 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_1003

omit [Fintype I] in
theorem ec76064_1803_1_1008 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_1003

omit [Fintype I] in
theorem ec76064_1803_1_1009 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_1003

omit [Fintype I] in
theorem ec76064_1803_1_1010 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_1003 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_1003

omit [Fintype I] in
theorem ec76064_1803_1_1023 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1028 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_112 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1029 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1030 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_156 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1031 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_156 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1034 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_269 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1036 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1021 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1038 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1040 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_269 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1041 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1019 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1044 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1045 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1021 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1046 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1043 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1047 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1043 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1048 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1043 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1049 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1043 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1050 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1043 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1052 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_81 (ec76064_1803_1_589 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_752 I ec_h0 B ec76064_1803_1_81 (ec76064_1803_1_13 B) (ec76064_1803_1_589 I ec_h0) (ec76064_1803_1_750 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1054 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1055 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1056 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_233 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1057 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_233 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1059 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1053 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1060 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1053 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1061 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1053 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1062 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1053 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1063 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1053 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1072 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_351) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1063 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_351

omit [Fintype I] in
theorem ec76064_1803_1_1097 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) ec76064_1803_1_64 (ec76064_1803_1_717 B) :=
  fun (B : Real) ↦ ec76064_1803_1_826 B ec76064_1803_1_64 (ec76064_1803_1_13 B) (ec76064_1803_1_717 B) (ec76064_1803_1_815 B)

omit [Fintype I] in
theorem ec76064_1803_1_1113 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_10 ec76064_1803_1_311 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_752 I ec_h0 B ec76064_1803_1_10 (ec76064_1803_1_161 I ec_h0) ec76064_1803_1_311 (ec76064_1803_1_1052 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1137 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) ec76064_1803_1_37 ec76064_1803_1_318 :=
  fun (B : Real) ↦ ec76064_1803_1_826 B ec76064_1803_1_37 (ec76064_1803_1_550 B) ec76064_1803_1_318 (ec76064_1803_1_1097 B)

omit [Fintype I] in
theorem ec76064_1803_1_1140 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_911 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103052)) (ec76064_1803_1_1111 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1149 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) ec76064_1803_1_138 ec76064_1803_1_805 :=
  fun (B : Real) ↦ ec76064_1803_1_991 B ec76064_1803_1_138 (ec76064_1803_1_550 B) ec76064_1803_1_805 (ec76064_1803_1_989 B)

omit [Fintype I] in
theorem ec76064_1803_1_1151 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 ec76064_1803_1_120 ec76064_1803_1_809 :=
  ec76064_1803_1_1002 ec76064_1803_1_120 ec76064_1803_1_636 ec76064_1803_1_809 ec76064_1803_1_1001

omit [Fintype I] in
theorem ec76064_1803_1_1159 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_63 (ec76064_1803_1_827 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1029 I ec_h0 ec76064_1803_1_63 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_827 I ec_h0) (ec76064_1803_1_1023 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1160 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_140 (ec76064_1803_1_950 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1044 I ec_h0 ec76064_1803_1_140 ec76064_1803_1_562 (ec76064_1803_1_950 I ec_h0) (ec76064_1803_1_1038 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1172 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_143 (ec76064_1803_1_951 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1055 I ec_h0 ec76064_1803_1_143 ec76064_1803_1_636 (ec76064_1803_1_951 I ec_h0) (ec76064_1803_1_1054 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1177 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) ec76064_1803_1_60 ec76064_1803_1_594 :=
  fun (B : Real) ↦ ec76064_1803_1_991 B ec76064_1803_1_60 ec76064_1803_1_562 ec76064_1803_1_594 (ec76064_1803_1_1149 B)

omit [Fintype I] in
theorem ec76064_1803_1_1180 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 ec76064_1803_1_47 ec76064_1803_1_590 :=
  ec76064_1803_1_1002 ec76064_1803_1_47 ec76064_1803_1_562 ec76064_1803_1_590 ec76064_1803_1_1151

omit [Fintype I] in
theorem ec76064_1803_1_1183 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_21 (ec76064_1803_1_754 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1029 I ec_h0 ec76064_1803_1_21 ec76064_1803_1_95 (ec76064_1803_1_754 I ec_h0) (ec76064_1803_1_1159 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1185 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_62 ec76064_1803_1_593 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1044 I ec_h0 ec76064_1803_1_62 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_593 (ec76064_1803_1_1160 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1186 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) ec76064_1803_1_40 ec76064_1803_1_347 :=
  fun (B : Real) ↦ ec76064_1803_1_991 B ec76064_1803_1_40 ec76064_1803_1_188 ec76064_1803_1_347 (ec76064_1803_1_1177 B)

omit [Fintype I] in
theorem ec76064_1803_1_1187 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_50 (ec76064_1803_1_868 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1055 I ec_h0 ec76064_1803_1_50 (ec76064_1803_1_161 I ec_h0) (ec76064_1803_1_868 I ec_h0) (ec76064_1803_1_1172 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1188 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 ec76064_1803_1_38 ec76064_1803_1_326 :=
  ec76064_1803_1_1002 ec76064_1803_1_38 ec76064_1803_1_188 ec76064_1803_1_326 ec76064_1803_1_1180

omit [Fintype I] in
theorem ec76064_1803_1_1191 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_242 (nat_lit 1)) :=
  fun (B : Real) ↦ ec76064_1803_1_990 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 143040)) (ec76064_1803_1_1186 B)

omit [Fintype I] in
theorem ec76064_1803_1_1193 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_20 ec76064_1803_1_327 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1044 I ec_h0 ec76064_1803_1_20 ec76064_1803_1_188 ec76064_1803_1_327 (ec76064_1803_1_1185 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1196 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_14 ec76064_1803_1_342 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1055 I ec_h0 ec76064_1803_1_14 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_342 (ec76064_1803_1_1187 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1197 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_233 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1057 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58920)) (ec76064_1803_1_1196 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1282 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_904 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_915 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1288 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_269 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1034 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1289 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_143 (ec76064_1803_1_951 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1172 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1293 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1045 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1302 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_140 (ec76064_1803_1_950 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1160 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1303 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1050 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1306 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_62 ec76064_1803_1_593 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1185 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1317 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1060 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1323 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1046 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1326 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_63 (ec76064_1803_1_827 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1159 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1329 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_233 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1056 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1331 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1049 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1335 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_233 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1057 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1336 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_904 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_917 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1339 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1021 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1036 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1341 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1023 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1344 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_903 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_903 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_903 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_916 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1347 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_156 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1031 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1349 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_269 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1040 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1355 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1043 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1048 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1358 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1140 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1360 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_910 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1361 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_156 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1030 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1367 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) ec76064_1803_1_21 (ec76064_1803_1_754 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1183 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1377 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1038 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1382 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_112 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1028 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1385 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 199962525716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 199962525716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_83 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_908 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1388 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) ec76064_1803_1_50 (ec76064_1803_1_868 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1187 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1390 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1043 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1047 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1391 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1053 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1059 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1396 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1041 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1398 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) ec76064_1803_1_20 ec76064_1803_1_327 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1193 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1406 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_128 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_748 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1408 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_750 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1411 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_10 ec76064_1803_1_311 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1113 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1414 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_764 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1418 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_751 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_766 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1425 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_128 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_753 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1428 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) ec76064_1803_1_81 (ec76064_1803_1_589 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1052 I ec_h0 B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_105

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_358 :
    Nat :=
  Nat.add ec99356_1262_1_277 ec99356_1262_1_231

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end


