-- Prove2me | Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
-- name    : OAIQ844VE088
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:25:15.616+00:00
-- url     : https://prove2.me/theorems/a4b67162-934f-5a5a-9cb7-7988328c6c65
-- title:
--   Definitions bundle OAIQ844VE088 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 477 declarations of OpenAI's Lean: 277 definitions and 200 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1326`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1332`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1369`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1388`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1414`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1419`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1428`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1461`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1462`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1472`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1476`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1507`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1536`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1555`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1563`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1577`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1578`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1580` and 237 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AmbientJets`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AmbientJets.lean), [`EffectiveVojta_Jacobian_JetRepresentatives`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/JetRepresentatives.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_WittHomogenization`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittHomogenization.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Vojta_Geometry_JetCounting_DimensionEstimate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/DimensionEstimate.lean), [`Vojta_Geometry_WittTransition_Filtration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/Filtration.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE054`, `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059` and `OAIQ844VE060` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE111`, `OAIQ844VE112`, `OAIQ844VE113`, `OAIQ844VE114`, `OAIQ844VE115` and `OAIQ844VE116`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_1c.hex_59.Def_OAIQ844VE057
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_94.hex_52.Def_OAIQ844VE059
import Definitions.hex_a6.hex_c5.Def_OAIQ844VE060

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittHomogenization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogenizing some rows of a scalar polynomial on Witt vectors

To evaluate at rational chart points we homogenize the output coordinates.
Consider a polynomial `f(x,y)` in Witt coordinates, with a degree bound
for each row. We assign weight `p^j` to slot `j` and use `L` to bound
the total degree (likewise weighted). Introduce another Witt row w.
We construct g(x,y,w) with the same row-degree bounds in x and y, such that

  g(x,w*y,w) = w₀^(s*L) f(x,y)

(s the length of the Witt vectors). This is possible thanks to
`exists_multiplier`: in the Witt ring, w divides Teich(w₀^s), with
quotient polynomial v of controlled degree in w. So we can evaluate
each monomial of f at (Teich(w₀^s)*x,v*y), and multiply by the appropriate
power of w₀.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {σ τ : Type}
local notation "k" => ZMod p

omit [NeZero s] in
/-- Evaluate at y/Teich(d), multiplying by d^L to clear denominators. -/
lemma clearEval {f : WP σ s k} {L : ℕ} (hf : Deg (wt p) L f)
    (d : WP τ s k) (y : σ → W p s (WP τ s k)) :
    ∃ g : WP τ s k,
      (∀ (v : σ → ℝ) (wt' : τ × Fin s → ℝ) (B u : ℝ),
        Deg (scaledWt p v) B f → Deg wt' u d →
        (∀ i, WDeg wt' (v i + u) (y i)) →
        Deg wt' (B + L * u) g) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (e : WP τ s k →ₐ[k] R) (x : σ → W p s R),
        (∀ i, W.map e (y i) = W.teich (e d) * x i) →
        e g = e d ^ L * waeval x f := by
  have bound m (hm : m ∈ f.support) : wtNat p m ≤ L := by
    rw [← Nat.cast_le (α := ℝ), cast_wtNat]
    exact hf m hm
  refine ⟨∑ m ∈ f.support, d ^ (L - wtNat p m) * waeval y (monomial m (f.coeff m)), ?_, ?_⟩
  · intro v wt' B u hf' hd hy
    refine Deg.sum fun m hm => ?_
    have hm' : Deg (scaledWt p (fun i => v i + u)) (B + u * wtNat p m)
        (monomial m (f.coeff m)) := by
      apply Deg.monomial
      rw [show scaledWt (s := s) p (fun i => v i + u) = scaledWt p v + u • wt p from
        _root_.funext fun _ => add_mul .., weight_add, weight_smul, cast_wtNat]
      exact add_le_add (hf' m hm) le_rfl
    refine ((hd.pow _).mul (hm'.waeval_scaled hy)).mono ?_
    rw [Nat.cast_sub (bound m hm)]
    exact le_of_eq (by ring)
  · intro R _ _ e x hx
    conv_rhs => rw [f.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, map_pow, algHom_waeval, _root_.funext hx,
      show monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      map_mul, map_mul, waeval_C, waeval_C, scale, mul_left_comm (algebraMap _ _ _),
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (bound m hm)]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AmbientJets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ambient jet representatives on each chart

Write `P = p ^ m` for Witt length `m + 1`. Homogenization handles
nonintegral chart coordinates. Taylor truncation retracts the ambient
Witt space onto the chart through weight `P`.

On the jet through weight `3P/4`, the Jacobian factors behave as
scalars because they occur to the power `P`. This gives scaled
representatives with controlled degree for invariant derivatives
of low weight through weight `P/2`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "P" => (p ^ m : ℕ)
local notation "D" => (T * P : ℕ)
local notation "s" => (m + 1 : ℕ)

variable {I : Type} [Fintype I]

-- The row degrees bound the weighted degree.
lemma charge [DecidableEq I] {f : WP (I ⊕ I) s k} {δ : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f)
    (v : I ⊕ I → ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Deg (scaledWt p v) ((δ + (1 + δ) * ∑ i, v (.inr i)) * D) f := by
  have h := hx.add_weight (sum_weight (fun i => (hy i).scaled (h0 (.inr i))) Finset.univ)
  rw [← Finset.sum_mul] at h
  refine (h.mono (le_of_eq (by ring))).mono_weight ?_
  rintro ⟨i | i, j⟩ <;> simp [scaledWt, ite_mul, mul_ite]
  exact mul_le_of_le_one_left (wt_nonneg p _) (h1 _)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_JetRepresentatives
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jet property of the seed

For a low-weight invariant derivative ∂F of the seed polynomial F,
we have ambient representatives on every chart:

  twist g_a ≡ retractionFactor j_a ∂F

Here j_a is a power of the cleared Jacobian. The twist is
the corresponding denominator and the retraction factor comes from
homogenization/retraction. Let B = ∑ t_a j_a be `linear` in the label,
to be made a gcd at the target. With the labels from `IntegralLabels` we
get

  b ∂F ≡ r g_star ≡ d ∑ t_a g_a.

Here we can interchangeably use scalar values for b, r, d and t_a
or the corresponding p^m-th powers of the base components.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

local notation "σ" => Index I A
local notation "s" => (C.m + 1 : ℕ)

variable {n δ K : ℝ}

section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => (p ^ C.m : ℕ)
local notation "k" => ZMod p
local notation "R" => WP σ s k
local notation "through" => ((P : ℝ) / 2)

lemma represent (u : LabelData I A)
    {z : σ → W p s k} (hz : z = fun i => ↑(C.label u i)) {f : R} {g : A → R}
    (h : ∀ a, Jet z through
      (↑(C.twist u.x) * g a) (↑(C.retractionFactor u * C.j u.x a : ℤ) * f)) :
    Jet z through (X (Index.b, 0) ^ P * f) (X (Index.r, 0) ^ P * g C.star) ∧
    Jet z through (X (Index.r, 0) ^ P * g C.star)
      (X (Index.d, 0) ^ P * ∑ a, X (Index.t a, 0) ^ P * g a) := by
  have var (i : σ) : Jet z through (X (i, 0) ^ P) (C.label u i) := by
    apply jet_value
    · rw [waeval_X, hz]
      exact map_intCast (W.base (p := p) («s» := s)) _
    · apply half_lt_self
      have : 0 < p := (Fact.out : p.Prime).pos
      positivity
  have left : Jet z through (X (Index.r, 0) ^ P * g C.star) (↑(C.label u .b) * f) := by
    refine ((var _).mul_right _).trans ?_
    rw [label, label, mul_assoc, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc]
    exact (h C.star).mul_left _
  refine ⟨((var _).mul_right _).trans left.symm, left.trans (Jet.symm ?_)⟩
  refine ((var _).mul (Jet.sum (fun _ _ => (var _).mul_right _))).trans ?_
  simp only [label, linear, Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
  refine Jet.sum fun a _ => ?_
  have ha := (h a).mul_left (↑(C.j u.x C.star) * ↑(u.t a))
  simp only [Int.cast_mul] at ha ⊢
  exact (Jet.of_eq (by ring)).trans (ha.trans (Jet.of_eq (by ring)))

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem ratioLt (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x < n * sgn sy y) : L b x + l < L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_lt (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_lt_iff₀ p.2.1, mul_comm _ (n : ℝ)]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1193 :
    Nat :=
  ec70991_6921_1_1175 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1199 :
    Nat :=
  ec70991_6921_1_1178 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1217 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_1193

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1220 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_22

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1238 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_22

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1256 :
    Nat :=
  Nat.add ec70991_6921_1_1238 (nat_lit 0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1258 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1262 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1284 :
    Nat :=
  ec70991_6921_1_35 ec70991_6921_1_1217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1288 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1295 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1313 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1256

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1315 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_1295

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1320 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_285

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1326 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_285

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1332 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1288

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1369 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_432

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1388 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_432

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1401 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_343 (ec70991_6921_1_1233 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1405 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_303 (ec70991_6921_1_1233 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1414 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_532

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1416 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1410 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1410 I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1410 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1418 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1419 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1369

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1422 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1410 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1423 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1428 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_532

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1430 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_217 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1432 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_217 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1461 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1462 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1472 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_635

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1476 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_635

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1485 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_688

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1492 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_943 r I A C) a → @LE.le.{0} Real Real.instLE (ec70991_6921_1_943 r I A C) (ec70991_6921_1_934 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) a :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_943 r I A C) (ec70991_6921_1_934 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1507 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_728

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1508 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_728

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1528 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_740

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1532 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_740

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1536 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_1528

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1539 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_801

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1541 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_801

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1555 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_841

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1563 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_841

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1577 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_876

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1578 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_876

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1580 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_926

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1583 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_926

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1605 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_963

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1609 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_963

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1616 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_1609

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1619 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_6921_1_1605

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1623 :
    Nat :=
  Nat.mul (nat_lit 12) ec70991_6921_1_1605

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1630 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_1001

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1631 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_1001

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1634 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_303 (ec70991_6921_1_1552 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1636 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_343 (ec70991_6921_1_1552 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1647 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_1045

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1652 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_1045

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1670 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_1085

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1671 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_1085

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1687 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_1106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1694 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_1106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1708 :
    Nat :=
  ec70991_6921_1_1178 ec70991_6921_1_1129

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1717 :
    Nat :=
  ec70991_6921_1_1175 ec70991_6921_1_1129

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1765 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1767 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_339 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1768 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_339 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1773 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1777 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1772 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1780 :
    Nat :=
  Nat.add ec70991_6921_1_1199 ec70991_6921_1_1288

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1794 :
    Nat :=
  ec70991_6921_1_35 ec70991_6921_1_1780

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1845 :
    Nat :=
  Nat.add ec70991_6921_1_1295 ec70991_6921_1_1388

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1854 :
    Nat :=
  ec70991_6921_1_26 ec70991_6921_1_1845

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1878 :
    Nat :=
  Nat.add ec70991_6921_1_1428 ec70991_6921_1_1462

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1890 :
    Nat :=
  ec70991_6921_1_26 ec70991_6921_1_1878

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1901 :
    Nat :=
  Nat.add ec70991_6921_1_1507 ec70991_6921_1_1414

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1902 :
    Nat :=
  Nat.add ec70991_6921_1_1315 ec70991_6921_1_1536

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1904 :
    Nat :=
  Nat.add ec70991_6921_1_1262 ec70991_6921_1_1577

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1911 :
    Nat :=
  Nat.add ec70991_6921_1_1419 ec70991_6921_1_1532

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1913 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec70991_6921_1_1902

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1916 :
    Nat :=
  ec70991_6921_1_26 ec70991_6921_1_1901

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1925 :
    Nat :=
  Nat.add ec70991_6921_1_1258 ec70991_6921_1_1623

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1932 :
    Nat :=
  Nat.add ec70991_6921_1_1605 ec70991_6921_1_1332

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1934 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1925

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1943 :
    Nat :=
  Nat.add ec70991_6921_1_1652 ec70991_6921_1_1332

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1950 :
    Nat :=
  Nat.add ec70991_6921_1_1320 ec70991_6921_1_1671

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1953 :
    Nat :=
  Nat.add ec70991_6921_1_1461 ec70991_6921_1_1605

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1959 :
    Nat :=
  Nat.add ec70991_6921_1_1485 ec70991_6921_1_1583

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1960 :
    Nat :=
  ec70991_6921_1_26 ec70991_6921_1_1953

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1961 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1950

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1966 :
    Nat :=
  Nat.add ec70991_6921_1_1717 ec70991_6921_1_1326

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1970 :
    Nat :=
  Nat.add ec70991_6921_1_1631 ec70991_6921_1_1472

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1975 :
    Nat :=
  Nat.add ec70991_6921_1_1555 ec70991_6921_1_1578

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1981 :
    Nat :=
  Nat.add ec70991_6921_1_1476 ec70991_6921_1_1687

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1990 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1981

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1995 :
    Nat :=
  Nat.add ec70991_6921_1_1616 ec70991_6921_1_1563

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2008 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1995

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2011 :
    Nat :=
  Nat.add ec70991_6921_1_1580 ec70991_6921_1_1619

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2021 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2011

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2032 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_143 (ec70991_6921_1_736 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1423 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_736 I ec_h0) (ec70991_6921_1_1418 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2058 :
    Nat :=
  Nat.add ec70991_6921_1_1913 ec70991_6921_1_1284

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2079 :
    Nat :=
  Nat.add ec70991_6921_1_1911 ec70991_6921_1_1508

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2083 :
    Nat :=
  ec70991_6921_1_26 ec70991_6921_1_2079

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2091 :
    Nat :=
  Nat.add ec70991_6921_1_1539 ec70991_6921_1_1943

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2092 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2091

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2097 :
    Nat :=
  Nat.add ec70991_6921_1_1630 ec70991_6921_1_1932

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2098 :
    Nat :=
  Nat.add ec70991_6921_1_1708 ec70991_6921_1_1904

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2104 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2098

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2105 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2097

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2106 :
    Nat :=
  Nat.add ec70991_6921_1_1975 ec70991_6921_1_1541

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2111 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2112 :
    Nat :=
  Nat.add ec70991_6921_1_1647 ec70991_6921_1_1966

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2114 :
    Nat :=
  Nat.add ec70991_6921_1_1670 ec70991_6921_1_1970

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2115 :
    Nat :=
  Nat.add ec70991_6921_1_1694 ec70991_6921_1_1959

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2116 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2121 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2122 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2147 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_37 ec70991_6921_1_457 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1423 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_156 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_2032 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2176 :
    Nat :=
  Nat.add ec70991_6921_1_1794 ec70991_6921_1_2008

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2183 :
    Nat :=
  Nat.add ec70991_6921_1_1990 ec70991_6921_1_1854

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2192 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_217 (ec70991_6921_1_1548 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1765 I ec_h0 ec70991_6921_1_217 ec70991_6921_1_248 (ec70991_6921_1_1548 I ec_h0) (ec70991_6921_1_1773 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2199 :
    Nat :=
  Nat.add ec70991_6921_1_1934 ec70991_6921_1_2021

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2229 :
    Nat :=
  Nat.add ec70991_6921_1_1313 ec70991_6921_1_2176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2234 :
    Nat :=
  Nat.add ec70991_6921_1_1916 ec70991_6921_1_2083

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2265 :
    Nat :=
  Nat.add ec70991_6921_1_1960 ec70991_6921_1_2111

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2299 :
    Nat :=
  Nat.add ec70991_6921_1_1961 ec70991_6921_1_2183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2345 :
    Nat :=
  Nat.add ec70991_6921_1_2105 ec70991_6921_1_2092

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2353 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_143 (ec70991_6921_1_1176 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1765 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_648 I ec_h0) (ec70991_6921_1_1176 I ec_h0) (ec70991_6921_1_2192 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2354 :
    Nat :=
  Nat.add ec70991_6921_1_2104 ec70991_6921_1_2121

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2371 :
    Nat :=
  Nat.add ec70991_6921_1_1890 ec70991_6921_1_2265

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2374 :
    Nat :=
  Nat.add ec70991_6921_1_2058 ec70991_6921_1_2229

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2395 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2392 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2400 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_37 ec70991_6921_1_457 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1765 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_899 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_2353 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2414 :
    Nat :=
  Nat.add ec70991_6921_1_2116 ec70991_6921_1_2345

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2417 :
    Nat :=
  Nat.add ec70991_6921_1_2122 ec70991_6921_1_2354

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2420 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_339 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1767 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70991_6921_1_2400 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2425 :
    Nat :=
  Nat.add ec70991_6921_1_2199 ec70991_6921_1_2299

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2443 :
    Nat :=
  Nat.add ec70991_6921_1_2234 ec70991_6921_1_2371

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2486 :
    Nat :=
  Nat.add ec70991_6921_1_2374 ec70991_6921_1_2425

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2503 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2504 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2505 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2507 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2508 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2509 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2510 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2511 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2512 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2513 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2514 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2515 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2516 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2506 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2520 :
    Nat :=
  Nat.add ec70991_6921_1_2417 ec70991_6921_1_2414

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2522 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_270 I A C) ec70991_6921_1_1605 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (ec70991_6921_1_270 I A C)) (Nat.mul n_1 ec70991_6921_1_1605) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2509 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1605

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2570 :
    Nat :=
  Nat.add ec70991_6921_1_2443 ec70991_6921_1_2520

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2594 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1129 (ec70991_6921_1_2479 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_1129 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2479 r n I ec_h0 A C) (ec70991_6921_1_2507 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2621 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1106 (ec70991_6921_1_2473 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_1106 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2473 r n I ec_h0 A C) (ec70991_6921_1_2594 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2646 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_663 I A C ec70991_6921_1_129) r) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_663 I A C ec70991_6921_1_127) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder r (ec70991_6921_1_663 I A C ec70991_6921_1_129) (ec70991_6921_1_663 I A C ec70991_6921_1_127) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@pow_le_pow_right₀.{0} Real Real.instMonoidWithZero Real.instPreorder (ec70991_6921_1_193 I A C) ec70991_6921_1_129 ec70991_6921_1_127 Real.instZeroLEOneClass ec70991_6921_1_145 (ec70991_6921_1_2643 r n I ec_h0 A ec_h1 C h) (@of_decide_eq_true (@LE.le.{0} Nat instLENat ec70991_6921_1_129 ec70991_6921_1_127) ec70991_6921_1_381 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl.{1} Bool Bool.true))))) (@ec70991_6921_1_1 ec70991_6921_1_169 ec70991_6921_1_155 r (@zero_le_one.{0} Real Real.instZero Real.instOne ec70991_6921_1_12 Real.instZeroLEOneClass) (ec70991_6921_1_333 r n I ec_h0 A ec_h1 C h))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2652 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1085 (ec70991_6921_1_2452 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_1085 (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_2452 r n I ec_h0 A C) (ec70991_6921_1_2621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2661 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) ec70991_6921_1_1970 → @Eq.{1} Real (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1670 ec70991_6921_1_1970) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) ec70991_6921_1_1670 ec70991_6921_1_1970 (ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_1085 (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_2452 r n I ec_h0 A C) (ec70991_6921_1_2621 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2683 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1897 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_1045) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_1045 (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_2434 r n I ec_h0 A C) (ec70991_6921_1_2652 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2684 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1045 (ec70991_6921_1_2434 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_1045 (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_2434 r n I ec_h0 A C) (ec70991_6921_1_2652 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2685 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_1897 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_1045) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_1045 (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_2434 r n I ec_h0 A C) (ec70991_6921_1_2652 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2735 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_749 ec70991_6921_1_1332 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1897 r I ec_h0 A C) ec70991_6921_1_749) (Nat.add ec70991_6921_1_1652 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_1897 r I ec_h0 A C) ec70991_6921_1_749 ec70991_6921_1_1652 ec70991_6921_1_1332 (ec70991_6921_1_2685 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2741 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) ec70991_6921_1_1966 → @Eq.{1} Real (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1647 ec70991_6921_1_1966) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) ec70991_6921_1_1647 ec70991_6921_1_1966 (ec70991_6921_1_2683 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2745 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_714 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_1001) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_1001 (ec70991_6921_1_714 I A C) (ec70991_6921_1_2419 r n I ec_h0 A C) (ec70991_6921_1_2684 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2746 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_1001 (ec70991_6921_1_2419 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_1001 (ec70991_6921_1_714 I A C) (ec70991_6921_1_2419 r n I ec_h0 A C) (ec70991_6921_1_2684 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2747 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_714 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_1001) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_1001 (ec70991_6921_1_714 I A C) (ec70991_6921_1_2419 r n I ec_h0 A C) (ec70991_6921_1_2684 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2791 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1477 I ec_h0 A C) ec70991_6921_1_1472 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C)) (Nat.add ec70991_6921_1_1631 ec70991_6921_1_1472) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C) ec70991_6921_1_1631 ec70991_6921_1_1472 (ec70991_6921_1_2745 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2792 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_945 I A C) ec70991_6921_1_1932 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_714 I A C) (ec70991_6921_1_945 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1630 ec70991_6921_1_1932) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2511 r n I ec_h0 A C (ec70991_6921_1_714 I A C) (ec70991_6921_1_945 I A C) ec70991_6921_1_1630 ec70991_6921_1_1932 (ec70991_6921_1_2747 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2807 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_270 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_963) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_963 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2412 r n I ec_h0 A C) (ec70991_6921_1_2746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2808 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_963 (ec70991_6921_1_2412 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_963 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2412 r n I ec_h0 A C) (ec70991_6921_1_2746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2809 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_270 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_963) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_963 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2412 r n I ec_h0 A C) (ec70991_6921_1_2746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2826 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 12) ec70991_6921_1_1605) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2522 r n I ec_h0 A C (nat_lit 12) (ec70991_6921_1_2807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2827 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 3) ec70991_6921_1_1605) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2522 r n I ec_h0 A C (nat_lit 3) (ec70991_6921_1_2807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2828 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19) (ec70991_6921_1_270 I A C))) (Nat.mul (nat_lit 19) ec70991_6921_1_1609) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2508 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1609 (nat_lit 19) (ec70991_6921_1_2809 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2832 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_749 ec70991_6921_1_1332 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_270 I A C) ec70991_6921_1_749) (Nat.add ec70991_6921_1_1605 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_749 ec70991_6921_1_1605 ec70991_6921_1_1332 (ec70991_6921_1_2807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2848 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_820 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_926) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_926 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2401 r n I ec_h0 A C) (ec70991_6921_1_2808 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2849 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_926 (ec70991_6921_1_2401 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_926 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2401 r n I ec_h0 A C) (ec70991_6921_1_2808 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2850 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_820 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_926) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_926 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2401 r n I ec_h0 A C) (ec70991_6921_1_2808 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2872 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1563 → @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1616 ec70991_6921_1_1563) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C (ec70991_6921_1_429 I A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1616 ec70991_6921_1_1563 (ec70991_6921_1_2828 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2885 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_382 I A C) ec70991_6921_1_1619 → @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1580 ec70991_6921_1_1619) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) ec70991_6921_1_1580 ec70991_6921_1_1619 (ec70991_6921_1_2848 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2899 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_24 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_876) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_876 (ec70991_6921_1_24 r) (ec70991_6921_1_2387 r n I ec_h0 A C) (ec70991_6921_1_2849 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2900 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_24 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_876) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_876 (ec70991_6921_1_24 r) (ec70991_6921_1_2387 r n I ec_h0 A C) (ec70991_6921_1_2849 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2901 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_876 (ec70991_6921_1_2387 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_876 (ec70991_6921_1_24 r) (ec70991_6921_1_2387 r n I ec_h0 A C) (ec70991_6921_1_2849 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2928 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_816 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_841) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_841 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2376 r n I ec_h0 A C) (ec70991_6921_1_2901 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2929 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_816 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_841) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_841 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2376 r n I ec_h0 A C) (ec70991_6921_1_2901 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2930 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_841 (ec70991_6921_1_2376 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_841 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2376 r n I ec_h0 A C) (ec70991_6921_1_2901 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2951 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_24 r)) ec70991_6921_1_1578 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1555 ec70991_6921_1_1578) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2512 r n I ec_h0 A C (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1555 ec70991_6921_1_1578 (ec70991_6921_1_2928 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2956 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_979 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_801) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_801 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_2351 n I ec_h0 A C) (ec70991_6921_1_2930 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2957 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_979 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_801) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_801 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_2351 n I ec_h0 A C) (ec70991_6921_1_2930 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2958 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_801 (ec70991_6921_1_2351 n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_801 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_2351 n I ec_h0 A C) (ec70991_6921_1_2930 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2978 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1979 r I ec_h0 A C) ec70991_6921_1_1943 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1979 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1539 ec70991_6921_1_1943) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2511 r n I ec_h0 A C (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1979 r I ec_h0 A C) ec70991_6921_1_1539 ec70991_6921_1_1943 (ec70991_6921_1_2956 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2980 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_740 (ec70991_6921_1_2301 n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_740 ec70991_6921_1_97 (ec70991_6921_1_2301 n I ec_h0 A C) (ec70991_6921_1_2958 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2981 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_740) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_740 ec70991_6921_1_97 (ec70991_6921_1_2301 n I ec_h0 A C) (ec70991_6921_1_2958 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2982 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_740) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_740 ec70991_6921_1_97 (ec70991_6921_1_2301 n I ec_h0 A C) (ec70991_6921_1_2958 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3008 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_6921_1_97) (Nat.mul (nat_lit 256) ec70991_6921_1_1528) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2509 r n I ec_h0 A C ec70991_6921_1_97 ec70991_6921_1_1528 (nat_lit 256) (ec70991_6921_1_2982 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3012 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_728 (ec70991_6921_1_2287 n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_728 ec70991_6921_1_91 (ec70991_6921_1_2287 n I ec_h0 A C) (ec70991_6921_1_2980 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3013 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_728) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_728 ec70991_6921_1_91 (ec70991_6921_1_2287 n I ec_h0 A C) (ec70991_6921_1_2980 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3014 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_728) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_728 ec70991_6921_1_91 (ec70991_6921_1_2287 n I ec_h0 A C) (ec70991_6921_1_2980 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3029 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_707 ec70991_6921_1_1414 → @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1507 ec70991_6921_1_1414) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1507 ec70991_6921_1_1414 (ec70991_6921_1_3014 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3034 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_936 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_688) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_688 (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_2241 n I ec_h0 A C) (ec70991_6921_1_3012 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3035 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_688 (ec70991_6921_1_2241 n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_688 (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_2241 n I ec_h0 A C) (ec70991_6921_1_3012 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3036 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_936 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_688) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_688 (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_2241 n I ec_h0 A C) (ec70991_6921_1_3012 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3054 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_820 I A C) ec70991_6921_1_1583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C)) (Nat.add ec70991_6921_1_1485 ec70991_6921_1_1583) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C) ec70991_6921_1_1485 ec70991_6921_1_1583 (ec70991_6921_1_3036 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3056 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_635 (ec70991_6921_1_2171 n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_635 (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_2171 n I ec_h0 A C) (ec70991_6921_1_3035 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3057 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1477 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_635) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_635 (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_2171 n I ec_h0 A C) (ec70991_6921_1_3035 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3058 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_1477 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_635) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_635 (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_2171 n I ec_h0 A C) (ec70991_6921_1_3035 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3077 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_573 (ec70991_6921_1_2134 I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_573 (ec70991_6921_1_33 n) (ec70991_6921_1_2134 I ec_h0 A C) (ec70991_6921_1_3056 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3078 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_33 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_573) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_573 (ec70991_6921_1_33 n) (ec70991_6921_1_2134 I ec_h0 A C) (ec70991_6921_1_3056 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3079 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_33 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_573) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_573 (ec70991_6921_1_33 n) (ec70991_6921_1_2134 I ec_h0 A C) (ec70991_6921_1_3056 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3082 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1687 → @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1476 ec70991_6921_1_1687) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1476 ec70991_6921_1_1687 (ec70991_6921_1_3057 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3102 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_270 I A C) ec70991_6921_1_1605 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1461 ec70991_6921_1_1605) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2511 r n I ec_h0 A C (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) ec70991_6921_1_1461 ec70991_6921_1_1605 (ec70991_6921_1_3079 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3104 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_707) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_532) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_532 ec70991_6921_1_707 (ec70991_6921_1_2084 I ec_h0 A C) (ec70991_6921_1_3077 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3105 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_532 (ec70991_6921_1_2084 I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_532 ec70991_6921_1_707 (ec70991_6921_1_2084 I ec_h0 A C) (ec70991_6921_1_3077 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3106 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_532) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_532 ec70991_6921_1_707 (ec70991_6921_1_2084 I ec_h0 A C) (ec70991_6921_1_3077 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3125 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_33 n) ec70991_6921_1_1462 → @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1428 ec70991_6921_1_1462) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2511 r n I ec_h0 A C ec70991_6921_1_707 (ec70991_6921_1_33 n) ec70991_6921_1_1428 ec70991_6921_1_1462 (ec70991_6921_1_3104 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3126 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_432) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_432 ec70991_6921_1_98 (ec70991_6921_1_2061 I ec_h0 A C) (ec70991_6921_1_3105 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3127 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_432) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_432 ec70991_6921_1_98 (ec70991_6921_1_2061 I ec_h0 A C) (ec70991_6921_1_3105 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3128 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_432 (ec70991_6921_1_2061 I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_432 ec70991_6921_1_98 (ec70991_6921_1_2061 I ec_h0 A C) (ec70991_6921_1_3105 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3133 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1580 ec70991_6921_1_1619) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2885 r n I ec_h0 A C (ec70991_6921_1_2827 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3142 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_98)) (Nat.mul (nat_lit 1) ec70991_6921_1_1369) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2508 r n I ec_h0 A C ec70991_6921_1_98 ec70991_6921_1_1369 (nat_lit 1) (ec70991_6921_1_3126 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3143 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_1681 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_285) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_285 (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1695 I A C) (ec70991_6921_1_3128 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3144 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1681 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_285) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_285 (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1695 I A C) (ec70991_6921_1_3128 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3145 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_285 (ec70991_6921_1_1695 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_285 (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1695 I A C) (ec70991_6921_1_3128 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3157 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) ec70991_6921_1_1532 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1419 ec70991_6921_1_1532) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2512 r n I ec_h0 A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1419 ec70991_6921_1_1532 (ec70991_6921_1_3142 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3158 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_192) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_192 ec70991_6921_1_699 (ec70991_6921_1_1382 I A C) (ec70991_6921_1_3145 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3159 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_192) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_192 ec70991_6921_1_699 (ec70991_6921_1_1382 I A C) (ec70991_6921_1_3145 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3160 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_192 (ec70991_6921_1_1382 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_192 ec70991_6921_1_699 (ec70991_6921_1_1382 I A C) (ec70991_6921_1_3145 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3171 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1671 → @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1320 ec70991_6921_1_1671) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1320 ec70991_6921_1_1671 (ec70991_6921_1_3144 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3176 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1476 ec70991_6921_1_1687) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3082 r n I ec_h0 A C (ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_1106 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2473 r n I ec_h0 A C) (ec70991_6921_1_2594 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3182 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (ec70991_6921_1_822 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_131) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_131 (ec70991_6921_1_822 I A C) ec70991_6921_1_783 (ec70991_6921_1_3160 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3183 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_131 ec70991_6921_1_783 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_131 (ec70991_6921_1_822 I A C) ec70991_6921_1_783 (ec70991_6921_1_3160 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3184 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_822 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_131) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_131 (ec70991_6921_1_822 I A C) ec70991_6921_1_783 (ec70991_6921_1_3160 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3185 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_6921_1_699)) (Nat.mul (nat_lit 594) ec70991_6921_1_1295) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2508 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_1295 (nat_lit 594) (ec70991_6921_1_3159 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3186 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_699) (Nat.mul (nat_lit 1) ec70991_6921_1_1288) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2509 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_1288 (nat_lit 1) (ec70991_6921_1_3158 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3187 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_98 ec70991_6921_1_1388 → @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1295 ec70991_6921_1_1388) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1295 ec70991_6921_1_1388 (ec70991_6921_1_3159 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3189 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1616 ec70991_6921_1_1563) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2872 r n I ec_h0 A C (ec70991_6921_1_2929 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3201 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) ec70991_6921_1_22 ec70991_6921_1_396 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2503 r n I ec_h0 A C ec70991_6921_1_22 ec70991_6921_1_266 ec70991_6921_1_396 (ec70991_6921_1_3183 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3202 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 ec70991_6921_1_22) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_22 ec70991_6921_1_266 ec70991_6921_1_396 (ec70991_6921_1_3183 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3203 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_266) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 ec70991_6921_1_22) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_22 ec70991_6921_1_266 ec70991_6921_1_396 (ec70991_6921_1_3183 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3204 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_24 r) ec70991_6921_1_1577 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1262 ec70991_6921_1_1577) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1262 ec70991_6921_1_1577 (ec70991_6921_1_3182 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3205 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_398 I A C) ec70991_6921_1_1623 → @Eq.{1} Real (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1258 ec70991_6921_1_1623) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) ec70991_6921_1_1258 ec70991_6921_1_1623 (ec70991_6921_1_3184 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3206 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_163 ec70991_6921_1_1536 → @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1315 ec70991_6921_1_1536) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2511 r n I ec_h0 A C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1315 ec70991_6921_1_1536 (ec70991_6921_1_3185 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3219 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1161 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2504 r n I ec_h0 A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66480)) (ec70991_6921_1_3201 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3220 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1161 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2505 r n I ec_h0 A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66480)) (ec70991_6921_1_3201 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3221 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_981 r I A C) (ec70991_6921_1_1681 I ec_h0 A C)) (Nat.add ec70991_6921_1_1717 ec70991_6921_1_1326) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C (ec70991_6921_1_981 r I A C) (ec70991_6921_1_1681 I ec_h0 A C) ec70991_6921_1_1717 ec70991_6921_1_1326 (ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_1129 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2479 r n I ec_h0 A C) (ec70991_6921_1_2507 r n I ec_h0 A C)) (ec70991_6921_1_3143 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3222 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq.{1} Real ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1238 (nat_lit 0)) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_1238 (nat_lit 0) (ec70991_6921_1_3203 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3223 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_749 ec70991_6921_1_1332 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_266 ec70991_6921_1_749) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2514 r n I ec_h0 A C ec70991_6921_1_266 ec70991_6921_1_749 ec70991_6921_1_1220 ec70991_6921_1_1332 (ec70991_6921_1_3202 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3224 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1555 ec70991_6921_1_1578) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2951 r n I ec_h0 A C (ec70991_6921_1_2900 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3235 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1238 (nat_lit 0)) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3222 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70991_6921_1_2506 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3236 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1238 (nat_lit 0)) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3235 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3237 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_699 ec70991_6921_1_1288 → @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1199 ec70991_6921_1_1288) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_1199 ec70991_6921_1_1288 (ec70991_6921_1_3219 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3240 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1541 → @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1975 ec70991_6921_1_1541) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C (ec70991_6921_1_902 r I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1975 ec70991_6921_1_1541 (ec70991_6921_1_3224 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3251 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1193) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2506 r n I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_1193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_2506 r n I ec_h0 A C)) (ec70991_6921_1_3220 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3252 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1193) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3251 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3254 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1256) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1256 Bool.false (nat_lit 255) (ec70991_6921_1_3236 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3258 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C)) (Nat.add ec70991_6921_1_1631 ec70991_6921_1_1472) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2791 r n I ec_h0 A C (ec70991_6921_1_3058 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3262 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1781)) ec70991_6921_1_1217) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1217 Bool.true (nat_lit 1781) (ec70991_6921_1_3252 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3272 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1313 ec70991_6921_1_2176) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1313 ec70991_6921_1_2176 Bool.false Bool.false (ec70991_6921_1_3254 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3277 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1320 ec70991_6921_1_1671) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3171 r n I ec_h0 A C (ec70991_6921_1_2505 r n I ec_h0 A C ec70991_6921_1_1085 (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_2452 r n I ec_h0 A C) (ec70991_6921_1_2621 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3282 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C)) (Nat.add ec70991_6921_1_1485 ec70991_6921_1_1583) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3054 r n I ec_h0 A C (ec70991_6921_1_2850 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3300 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1461 ec70991_6921_1_1605) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3102 r n I ec_h0 A C (ec70991_6921_1_2807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3338 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1897 r I ec_h0 A C) ec70991_6921_1_749) (Nat.add ec70991_6921_1_1652 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2735 r n I ec_h0 A C (ec70991_6921_1_3186 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3363 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1647 ec70991_6921_1_1966) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2741 r n I ec_h0 A C (ec70991_6921_1_3221 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3372 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_1425 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1694 ec70991_6921_1_1959) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_1425 I ec_h0 A C) ec70991_6921_1_1694 ec70991_6921_1_1959 (ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_1106 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2473 r n I ec_h0 A C) (ec70991_6921_1_2594 r n I ec_h0 A C)) (ec70991_6921_1_3282 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3374 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1670 ec70991_6921_1_1970) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2661 r n I ec_h0 A C (ec70991_6921_1_3258 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3376 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_270 I A C) ec70991_6921_1_749) (Nat.add ec70991_6921_1_1605 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2832 r n I ec_h0 A C (ec70991_6921_1_3186 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3383 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1258 ec70991_6921_1_1623) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3205 r n I ec_h0 A C (ec70991_6921_1_2826 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3393 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1262 ec70991_6921_1_1577) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3204 r n I ec_h0 A C (ec70991_6921_1_2899 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3401 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1507 ec70991_6921_1_1414) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3029 r n I ec_h0 A C (ec70991_6921_1_3106 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3404 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1507 ec70991_6921_1_1414) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3401 r n I ec_h0 A C ec70991_6921_1_827

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3408 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1419 ec70991_6921_1_1532) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3157 r n I ec_h0 A C (ec70991_6921_1_2981 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3410 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_6921_1_1901) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1901 Bool.false (nat_lit 767) (ec70991_6921_1_3404 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3414 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_91 ec70991_6921_1_1508 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1911 ec70991_6921_1_1508) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2515 r n I ec_h0 A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1911 ec70991_6921_1_1508 (ec70991_6921_1_3408 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3417 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1916 ec70991_6921_1_2083) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1916 ec70991_6921_1_2083 Bool.false Bool.false (ec70991_6921_1_3410 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3420 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1708 ec70991_6921_1_1904) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2510 r n I ec_h0 A C (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) ec70991_6921_1_1708 ec70991_6921_1_1904 (ec70991_6921_1_2504 r n I ec_h0 A C ec70991_6921_1_1129 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2479 r n I ec_h0 A C) (ec70991_6921_1_2507 r n I ec_h0 A C)) (ec70991_6921_1_3393 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3426 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1428 ec70991_6921_1_1462) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3125 r n I ec_h0 A C (ec70991_6921_1_3078 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3429 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1975 ec70991_6921_1_1541) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3240 r n I ec_h0 A C (ec70991_6921_1_2957 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3434 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1315 ec70991_6921_1_1536) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3206 r n I ec_h0 A C (ec70991_6921_1_3008 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3435 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1315 ec70991_6921_1_1536) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3434 r n I ec_h0 A C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3443 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2)) ec70991_6921_1_1902) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1902 Bool.false (nat_lit 2) (ec70991_6921_1_3435 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3453 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_1284 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1913 ec70991_6921_1_1284) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1913 ec70991_6921_1_1284 Bool.false Bool.true (ec70991_6921_1_3443 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3462 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_714 I A C) (ec70991_6921_1_945 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1630 ec70991_6921_1_1932) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2792 r n I ec_h0 A C (ec70991_6921_1_3376 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3478 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1295 ec70991_6921_1_1388) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3187 r n I ec_h0 A C (ec70991_6921_1_3127 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3479 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1295 ec70991_6921_1_1388) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3478 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3486 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_6921_1_1845) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1845 Bool.false (nat_lit 767) (ec70991_6921_1_3479 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3490 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1979 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1539 ec70991_6921_1_1943) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2978 r n I ec_h0 A C (ec70991_6921_1_3338 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3519 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1199 ec70991_6921_1_1288) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3237 r n I ec_h0 A C (ec70991_6921_1_3158 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3520 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1199 ec70991_6921_1_1288) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3519 r n I ec_h0 A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3521 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2506 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_266 ec70991_6921_1_749) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3223 r n I ec_h0 A C (ec70991_6921_1_3186 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3532 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1781)) ec70991_6921_1_1780) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1780 Bool.false (nat_lit 1781) (ec70991_6921_1_3520 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3541 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1794 ec70991_6921_1_2008) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1794 ec70991_6921_1_2008 Bool.false Bool.false (ec70991_6921_1_3532 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3552 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_936 I ec_h0)) (ec70991_6921_1_1178 ec70991_6921_1_688) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 66480) ec70991_6921_1_1161 (Nat.add (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_1178 ec70991_6921_1_688) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) Bool.true → @LT.lt.{0} Real Real.instLT ec70991_6921_1_938 (ec70991_6921_1_936 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) ec70991_6921_1_938 (ec70991_6921_1_936 I ec_h0) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332) (ec70991_6921_1_1178 ec70991_6921_1_688) (ec70991_6921_1_3521 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3563 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1911 ec70991_6921_1_1508) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3414 r n I ec_h0 A C (ec70991_6921_1_3013 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3564 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1911 ec70991_6921_1_1508) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3563 r n I ec_h0 A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3571 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_6921_1_2079) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2079 Bool.false (nat_lit 767) (ec70991_6921_1_3564 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3594 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 66480) ec70991_6921_1_1161 (Nat.add (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_1178 ec70991_6921_1_688) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) Bool.true → @LT.lt.{0} Real Real.instLT ec70991_6921_1_938 (ec70991_6921_1_936 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3552 r n I ec_h0 A C (ec70991_6921_1_3034 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3595 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 66480) ec70991_6921_1_1161 (Nat.add (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (ec70991_6921_1_1178 ec70991_6921_1_688) (Nat.add ec70991_6921_1_1220 ec70991_6921_1_1332))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) Bool.true → @LT.lt.{0} Real Real.instLT ec70991_6921_1_938 (ec70991_6921_1_936 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3594 r n I ec_h0 A C (nat_lit 255)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3596 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66480) ec70991_6921_1_1161 (ec70991_6921_1_2491 r n I ec_h0 A C)) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) Bool.true → @LT.lt.{0} Real Real.instLT ec70991_6921_1_938 (ec70991_6921_1_936 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3595 r n I ec_h0 A C (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3597 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1913 ec70991_6921_1_1284) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3453 r n I ec_h0 A C (ec70991_6921_1_3262 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3599 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2058 ec70991_6921_1_2229) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2058 ec70991_6921_1_2229 Bool.true Bool.false (ec70991_6921_1_3597 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3616 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1916 ec70991_6921_1_2083) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3417 r n I ec_h0 A C (ec70991_6921_1_3571 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3619 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2371 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2234 ec70991_6921_1_2371) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2234 ec70991_6921_1_2371 Bool.false Bool.false (ec70991_6921_1_3616 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3758 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1773 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3759 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_143 (ec70991_6921_1_736 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2032 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3760 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1640 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3766 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1772 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1777 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3768 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1410 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3770 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1410 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1410 I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1416 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3772 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_217 (ec70991_6921_1_1548 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2192 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3779 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1417 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3787 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_339 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2420 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3788 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1410 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1422 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3793 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1418 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3794 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1772 I ec_h0

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_DimensionEstimate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE

variable {α b : ℝ} {L : ℕ}

lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec76064_1803_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec76064_1803_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_1803_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec76064_1803_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec76064_1803_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) ec76064_1803_1_17

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec76064_1803_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) ec76064_1803_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) ec76064_1803_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1803_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec76064_1803_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) ec76064_1803_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) ec76064_1803_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) ec76064_1803_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) ec76064_1803_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1803_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1803_1_72

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) ec76064_1803_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_751 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_757 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_785 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_817 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_831 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_835 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_849 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec76064_1803_1_258 (ec76064_1803_1_776 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_1803_1_258 ec76064_1803_1_781

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_902 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_903 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_904 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_152 (ec76064_1803_1_824 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_921 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_152 (ec76064_1803_1_860 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_931 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_942 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_970 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_993 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1003 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1019 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1021 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1024 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1043 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1053 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1077 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1079 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1128 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1165 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1280 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1019 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1281 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1021 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1290 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1024 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1298 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_921 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1312 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1043 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1332 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_904 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1338 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_902 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1342 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1077 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1351 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1053 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1373 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1079 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1381 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_903 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1409 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_751 I ec_h0 B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1421 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1128 I ec_h0 B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_137 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_168 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec76064_2162_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_174 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec76064_2162_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_127) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_191 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_141 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_2162_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_242 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)) :=
  fun (b : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) (nat_lit 1) (ec76064_2162_1_5 b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec76064_2162_1_82 ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_282 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_207) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_2162_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec76064_2162_1_0 ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec76064_2162_1_73 ec76064_2162_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec76064_2162_1_20 ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982464) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1982464))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9360))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_369 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec76064_2162_1_82 ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40368))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46915672))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1982472))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91632))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec76064_2162_1_0 ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)) :=
  ec76064_2162_1_22 ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41904))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec76064_2162_1_73 ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 103022656))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_550 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_46) :=
  fun (M : Real) ↦ ec76064_2162_1_101 M ec76064_2162_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_569 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (M : Real) ↦ ec76064_2162_1_137 M ec76064_2162_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_571 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) ec76064_2162_1_80) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982464) ec76064_2162_1_80 R ec76064_2162_1_352

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  ec76064_2162_1_137 ec76064_2162_1_88 ec76064_2162_1_297

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_595 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_13) :=
  fun (K : Real) ↦ ec76064_2162_1_100 (ec76064_2162_1_15 K) ec76064_2162_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_597 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (R : Real) ↦ ec76064_2162_1_137 (ec76064_2162_1_491 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_49) :=
  ec76064_2162_1_106 ec76064_2162_1_91 ec76064_2162_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_49) :=
  ec76064_2162_1_106 ec76064_2162_1_150 ec76064_2162_1_281

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_58) :=
  ec76064_2162_1_130 ec76064_2162_1_150 ec76064_2162_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_617 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  ec76064_2162_1_137 ec76064_2162_1_150 ec76064_2162_1_297

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_618 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_58) :=
  ec76064_2162_1_130 ec76064_2162_1_88 ec76064_2162_1_390

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_624 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)) :=
  fun (M : Real) ↦ ec76064_2162_1_22 (ec76064_2162_1_546 M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_627 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (M : Real) ↦ ec76064_2162_1_20 (ec76064_2162_1_546 M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) ec76064_2162_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) ec76064_2162_1_59 ec76064_2162_1_251 ec76064_2162_1_387

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_730 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec76064_2162_1_671 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_732 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_140) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76064_2162_1_140 ec76064_2162_1_634

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  ec76064_2162_1_191 ec76064_2162_1_95 ec76064_2162_1_582

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_756 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_46) :=
  fun (R : Real) ↦ ec76064_2162_1_101 (ec76064_2162_1_491 R) ec76064_2162_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_758 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) ec76064_2162_1_23) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) ec76064_2162_1_23 (ec76064_2162_1_491 R) ec76064_2162_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_762 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_29) :=
  fun (R : Real) ↦ ec76064_2162_1_597 R ec76064_2162_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_763 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) ec76064_2162_1_48) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) ec76064_2162_1_48 (ec76064_2162_1_491 R) ec76064_2162_1_383

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_766 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_2162_1_125) :=
  ec76064_2162_1_191 ec76064_2162_1_89 ec76064_2162_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_769 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_141) :=
  ec76064_2162_1_193 ec76064_2162_1_95 ec76064_2162_1_607

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_141) :=
  ec76064_2162_1_193 ec76064_2162_1_88 ec76064_2162_1_604

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_781 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_18) :=
  fun (M : Real) ↦ ec76064_2162_1_116 ec76064_2162_1_150 (ec76064_2162_1_624 M)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_Filtration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

/-! ## Witt extension -/

variable {p s : ℕ} [Fact p.Prime]

variable [CharP R p]

/-- A Witt extension of a filtration with extra allowance `a_j` in slot j
(measured in units `p ^ j`). -/
def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end


