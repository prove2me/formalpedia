-- Prove2me | Definitions.hex_52.hex_cb.Def_OAIQ844VE085
-- name    : OAIQ844VE085
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:59.286065+00:00
-- url     : https://prove2.me/theorems/52cbbf00-980e-59c6-986b-7ac276188bb6
-- title:
--   Definitions bundle OAIQ844VE085 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 423 declarations of OpenAI's Lean: 119 definitions, 1 instance and 303 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1274`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1376`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1383`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1421`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1431`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1455`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1460`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1465`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1473`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1487`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1491`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1524`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1526`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1545`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1553`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1572`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1573`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1582` and 79 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_DerivativeIdealFiltration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealFiltration.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`Transcendence_Geo_Log_FormsSh`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Log/FormsSh.lean), [`Vojta_Geometry_JetCounting_BoxComparison`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/BoxComparison.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE043`, `OAIQ844VE053`, `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE109`, `OAIQ844VE110`, `OAIQ844VE111`, `OAIQ844VE112`, `OAIQ844VE114` and `OAIQ844VE115`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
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
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Quotient.Basic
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
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b2.hex_e6.Def_OAIQ844VE043
import Definitions.hex_46.hex_2c.Def_OAIQ844VE053
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_1c.hex_59.Def_OAIQ844VE057
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_94.hex_52.Def_OAIQ844VE059
import Definitions.hex_a6.hex_c5.Def_OAIQ844VE060
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_BoxComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient boxes and their slow dimension growth. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

variable {k}

variable {S : Finset R} {m n : ℕ}

lemma box_compare {L : ℕ} (hS : S.card ≤ L)
    {S' : Finset R} (hS' : S'.card ≤ L)
    (hc : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ))) :
    finrank k (box k S n) ≤ (L + 1) ^ (2*L + 1) * finrank k (box k S' n) := by
  obtain ⟨c, hcl, hc⟩ := hc
  let r := (L + 1) * n
  have hr : n ≤ (L + 1) * r := by
    unfold r; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : box k S n ≤ cost k S r := by
    apply le_trans box_le_cost
    apply cost_mono
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right n (hS.trans (Nat.le_succ _)))
  apply le_trans (Submodule.finrank_mono h1)
  apply le_trans (hc r)
  rw [pow_succ', mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Submodule.finrank_mono cost_le_box_nat)
  apply le_trans (Submodule.finrank_mono (box_mono (Nat.mul_le_mul_right _ hcl)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans (box_ratio hr)
  gcongr
  rw [pow_mul]
  have hl : 1 ≤ ((L : ℝ) + 1)^2 := one_le_pow₀ (by simp)
  apply le_trans _ (pow_le_pow_right₀ hl hS')
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold r; push_cast
  linear_combination hl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem ec70422_1646_1_1814 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_1794 n K I ec_h0)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false ec70422_1646_1_89 (ec70422_1646_1_1794 n K I ec_h0) (ec70422_1646_1_1812 n K I ec_h0 h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealFiltration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem deg_deriv (hf : DerivativeCertificate p F e d r f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) d (invDeriv p m f) :=
  (hf.deg.invDeriv m).mono (sub_le_self _ (weight_nonneg (wt_nonneg p) _))

/-! ## Products and determinants -/

variable [CharP K p]

theorem mul (hf : DerivativeCertificate p F e d r f) (hg : DerivativeCertificate p F e d' r' g) :
    DerivativeCertificate p F e (d + d') (r + r') (f * g) := by
  classical
  refine ⟨hf.deg.mul hg.deg, fun m hm => ?_⟩
  rw [mul_add, invDeriv_mul, sum_pow_char_pow]
  apply IdealRep.sum
  rintro ⟨i, j⟩ hij
  have hij' : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← hij', map_add] at hm
  rw [mul_pow]
  -- One of the factors has certified ideal membership.
  rcases lt_or_ge (Finsupp.weight (wt p) i) r with hi | hi
  · exact (hf.rep i hi).mul (by simpa only [Nat.cast_pow] using (hg.deg_deriv j).pow (p ^ e))
  · rw [mul_comm (invDeriv _ _ f ^ _), add_comm]
    exact (hg.rep j (by linarith only [hm, hi])).mul
      (by simpa only [Nat.cast_pow] using (hf.deg_deriv i).pow (p ^ e))

/-! ## Differentiation and root -/

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec70991_6921_1_278 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.T I A C) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.scale I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_307 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ci I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_365 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec70991_6921_1_89 I A C) ec70991_6921_1_121)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_89 I A C)) ec70991_6921_1_121) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec70991_6921_1_89 I A C) ec70991_6921_1_121

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_604 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_574

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_682 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_235 r (ec70991_6921_1_333 r n I ec_h0 A ec_h1 C h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_842 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_768 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_768 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_6921_1_768 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_846 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_782 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_782 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_782 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_782 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_782 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_782 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_782 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_782 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_782 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_782 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_782 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_782 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_782 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_6921_1_782 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_850 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_6921_1_772 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_879 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_772 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_772 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_850 r I A C).2.2.2.2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_884 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_768 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_768 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_768 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_768 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_768 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_842 r I A C).2.2.2.2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1038 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec70991_6921_1_584 I ec_h0) (ec70991_6921_1_708 I A C))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_584 I ec_h0)) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_708 I A C))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec70991_6921_1_584 I ec_h0) (ec70991_6921_1_708 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1057 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_1029 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec70991_6921_1_1029 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70991_6921_1_1029 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1143 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_179 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_268 (ec70991_6921_1_1010 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1144 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1145 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_24 r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_266 (ec70991_6921_1_24 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (ec70991_6921_1_682 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1146 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_153 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1150 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_179 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_306 (ec70991_6921_1_1010 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1151 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_153 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1152 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_288 (ec70991_6921_1_1010 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1153 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) d t :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_283 (ec70991_6921_1_1010 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1155 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1154 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1158 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1154 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1160 :
    Nat :=
  ec70991_6921_1_1141 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1167 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1154 n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1154 n I A C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1154 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1168 :
    Nat :=
  ec70991_6921_1_1147 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1180 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1177 I ec_h0 A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_1177 I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70991_6921_1_1177 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1185 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_65

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1189 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_65

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1196 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_1160

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1231 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1236 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1242 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_1185

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1255 :
    Nat :=
  ec70991_6921_1_13 ec70991_6921_1_1196

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1269 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1274 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1299 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_314

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1303 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_314

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1322 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_390

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1333 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 d t :=
  ec70991_6921_1_378 ec70991_6921_1_1148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1338 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1303

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1339 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 ec70991_6921_1_296 ec70991_6921_1_1148 :=
  ec70991_6921_1_414 ec70991_6921_1_1148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1340 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_390

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296 d) :=
  ec70991_6921_1_452 ec70991_6921_1_1148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_296 d) :=
  ec70991_6921_1_389 ec70991_6921_1_1148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1346 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_6921_1_1325

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1347 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_179 d) :=
  fun (n : Real) ↦ ec70991_6921_1_306 (ec70991_6921_1_1181 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1350 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_179 d) :=
  fun (n : Real) ↦ ec70991_6921_1_268 (ec70991_6921_1_1181 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1351 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1325

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1353 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) ec70991_6921_1_179 (ec70991_6921_1_1181 n) :=
  fun (n : Real) ↦ ec70991_6921_1_288 (ec70991_6921_1_1181 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1355 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) d t :=
  fun (n : Real) ↦ ec70991_6921_1_283 (ec70991_6921_1_1181 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1357 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1325

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1360 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1325

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1361 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1325 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1325 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1325

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1364 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_203 d) :=
  ec70991_6921_1_331 ec70991_6921_1_1211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1365 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1363 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1370 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_179 d) :=
  ec70991_6921_1_268 ec70991_6921_1_1216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1372 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 ec70991_6921_1_203 ec70991_6921_1_1211 :=
  ec70991_6921_1_291 ec70991_6921_1_1211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1373 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1363 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1363 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1376 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_548

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1379 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1363 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1363 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1381 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_179 d) :=
  ec70991_6921_1_306 ec70991_6921_1_1216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1383 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_548

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 d t :=
  ec70991_6921_1_293 ec70991_6921_1_1211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1387 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 d t :=
  ec70991_6921_1_283 ec70991_6921_1_1216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_203 d) :=
  ec70991_6921_1_330 ec70991_6921_1_1211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1391 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 ec70991_6921_1_179 ec70991_6921_1_1216 :=
  ec70991_6921_1_288 ec70991_6921_1_1216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1394 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1371 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1371

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1396 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1371

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1385

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1398 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1385 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1385

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1371 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1371

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1421 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_588

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1431 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_588

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1455 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_629

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1460 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_629

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1465 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_667

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1473 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_667

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1487 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_717

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1490 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mul (ec70991_6921_1_944 r I A C) (ec70991_6921_1_944 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1491 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_717

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1495 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_761

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1496 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1499 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_176 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1500 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_761

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1504 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1510 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_176 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1516 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1511 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1511 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1511 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1520 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1511 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1511 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1511 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1522 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1511 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1511 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1511 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1524 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_1495

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1526 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_805

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1530 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_805

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1542 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_832

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1545 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_832

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1553 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_888

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1556 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_888

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1572 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_932

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1573 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_932

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1582 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_947

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1585 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1149 I ec_h0) ec70991_6921_1_428 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1149 I ec_h0) ec70991_6921_1_664 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1149 I ec_h0) (Nat.add ec70991_6921_1_428 ec70991_6921_1_664) (Bool.or Bool.true Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1149 I ec_h0) ec70991_6921_1_428 ec70991_6921_1_664 Bool.true Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1587 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_947

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1589 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_6921_1_1573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1591 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_6921_1_1573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1594 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_1572

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1599 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_989

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1600 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_989

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1617 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_1052

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1628 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_1052

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1649 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_1076

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1656 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_1076

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1665 :
    Nat :=
  ec70991_6921_1_1141 ec70991_6921_1_1101

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1673 :
    Nat :=
  ec70991_6921_1_1147 ec70991_6921_1_1101

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1739 :
    Nat :=
  Nat.add ec70991_6921_1_1168 ec70991_6921_1_1189

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1753 :
    Nat :=
  ec70991_6921_1_13 ec70991_6921_1_1739

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1779 :
    Nat :=
  Nat.add ec70991_6921_1_1185 ec70991_6921_1_1299

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1785 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1154 n I A C) ec70991_6921_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1154 n I A C) ec70991_6921_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1154 n I A C) (Nat.add ec70991_6921_1_877 ec70991_6921_1_821) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1154 n I A C) ec70991_6921_1_877 ec70991_6921_1_821 Bool.false Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1792 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec70991_6921_1_1779

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1793 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_1546 r I A C) a → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_934 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) a :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_934 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1797 :
    Nat :=
  Nat.add ec70991_6921_1_1269 ec70991_6921_1_1299

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1800 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_352 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1804 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) d t :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1808 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_276 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1813 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1814 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1815 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) d t :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1817 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_276 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1818 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_352 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1819 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1806 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1820 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1807 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1823 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1806 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1828 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1806 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1829 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1807 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1807 r I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1807 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1830 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1806 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1832 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1807 r I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1807 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1807 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1835 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1806 r I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1806 r I A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1806 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1838 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1807 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1807 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1844 :
    Nat :=
  Nat.add ec70991_6921_1_1274 ec70991_6921_1_1431

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1846 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1363 n) ec70991_6921_1_810 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1363 n) ec70991_6921_1_865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1363 n) (Nat.add ec70991_6921_1_810 ec70991_6921_1_865) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1363 n) ec70991_6921_1_810 ec70991_6921_1_865 Bool.false Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1853 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1844

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1856 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1385 ec70991_6921_1_839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1385 ec70991_6921_1_859 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1385 (Nat.add ec70991_6921_1_839 ec70991_6921_1_859) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1385 ec70991_6921_1_839 ec70991_6921_1_859 Bool.false Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1858 :
    Nat :=
  Nat.add ec70991_6921_1_1340 ec70991_6921_1_1431

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1867 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1858

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1873 :
    Nat :=
  Nat.add ec70991_6921_1_1242 ec70991_6921_1_1524

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1877 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) ec70991_6921_1_115 (ec70991_6921_1_796 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1153 n I A C ec70991_6921_1_115 (ec70991_6921_1_33 n) (ec70991_6921_1_796 I A C) (ec70991_6921_1_1152 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1879 :
    Nat :=
  Nat.add ec70991_6921_1_1487 ec70991_6921_1_1322

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1883 :
    Nat :=
  ec70991_6921_1_8 ec70991_6921_1_1873

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1885 :
    Nat :=
  Nat.add ec70991_6921_1_1338 ec70991_6921_1_1500

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1886 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) ec70991_6921_1_10 (ec70991_6921_1_433 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) ec70991_6921_1_10 (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_433 I ec_h0) (ec70991_6921_1_1144 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1889 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1879

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1893 :
    Nat :=
  Nat.add ec70991_6921_1_1455 ec70991_6921_1_1473

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1900 :
    Nat :=
  Nat.add ec70991_6921_1_1376 ec70991_6921_1_1530

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1915 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1900

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1918 :
    Nat :=
  Nat.add ec70991_6921_1_1617 ec70991_6921_1_1231

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1929 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1918

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1931 :
    Nat :=
  Nat.add ec70991_6921_1_1421 ec70991_6921_1_1573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1940 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3071)) ec70991_6921_1_1931

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1945 :
    Nat :=
  Nat.add ec70991_6921_1_1594 ec70991_6921_1_1460

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1952 :
    Nat :=
  Nat.add ec70991_6921_1_1587 ec70991_6921_1_1465

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1956 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1945

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1967 :
    Nat :=
  Nat.add ec70991_6921_1_1545 ec70991_6921_1_1553

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1983 :
    Nat :=
  Nat.add ec70991_6921_1_1542 ec70991_6921_1_1600

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1984 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 ec70991_6921_1_200 ec70991_6921_1_930 :=
  ec70991_6921_1_1333 ec70991_6921_1_200 ec70991_6921_1_97 ec70991_6921_1_930 ec70991_6921_1_1339

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1991 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1983

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1993 :
    Nat :=
  Nat.add ec70991_6921_1_1582 ec70991_6921_1_1591

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1996 :
    Nat :=
  Nat.add ec70991_6921_1_1236 ec70991_6921_1_1797

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2002 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) ec70991_6921_1_115 ec70991_6921_1_1034 :=
  fun (n : Real) ↦ ec70991_6921_1_1355 n ec70991_6921_1_115 (ec70991_6921_1_33 n) ec70991_6921_1_1034 (ec70991_6921_1_1353 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2005 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1993

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2010 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1996

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 ec70991_6921_1_115 ec70991_6921_1_1034 :=
  ec70991_6921_1_1387 ec70991_6921_1_115 ec70991_6921_1_91 ec70991_6921_1_1034 ec70991_6921_1_1391

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2015 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 ec70991_6921_1_112 ec70991_6921_1_1042 :=
  ec70991_6921_1_1384 ec70991_6921_1_112 ec70991_6921_1_97 ec70991_6921_1_1042 ec70991_6921_1_1372

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2024 :
    Nat :=
  Nat.add ec70991_6921_1_1673 ec70991_6921_1_1589

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2027 :
    Nat :=
  Nat.add ec70991_6921_1_1628 ec70991_6921_1_1656

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2028 :
    Nat :=
  Nat.add ec70991_6921_1_1853 ec70991_6921_1_1255

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2033 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2024

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2043 :
    Nat :=
  Nat.add ec70991_6921_1_1649 ec70991_6921_1_1665

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2048 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2043

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2059 :
    Nat :=
  Nat.add ec70991_6921_1_1893 ec70991_6921_1_1383

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2064 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2059

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2066 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C) ec70991_6921_1_4 (ec70991_6921_1_559 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1153 n I A C ec70991_6921_1_4 ec70991_6921_1_155 (ec70991_6921_1_559 I A C) (ec70991_6921_1_1877 n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2067 :
    Nat :=
  Nat.add ec70991_6921_1_1885 ec70991_6921_1_1491

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2071 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) ec70991_6921_1_114 (ec70991_6921_1_786 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1496 I A C ec70991_6921_1_114 (ec70991_6921_1_818 I A C) (ec70991_6921_1_786 I A C) (ec70991_6921_1_1504 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2075 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_2067

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2094 :
    Nat :=
  Nat.add ec70991_6921_1_1556 ec70991_6921_1_1952

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2095 :
    Nat :=
  Nat.add ec70991_6921_1_1526 ec70991_6921_1_1967

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2099 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2094

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2100 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2095

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 ec70991_6921_1_109 ec70991_6921_1_691 :=
  ec70991_6921_1_1333 ec70991_6921_1_109 ec70991_6921_1_98 ec70991_6921_1_691 ec70991_6921_1_1984

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2146 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_723 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1149 I ec_h0) (Nat.add (nat_lit 0) ec70991_6921_1_323) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_1149 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_723 I ec_h0) (nat_lit 0) ec70991_6921_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_1149 I ec_h0)) (ec70991_6921_1_1146 I ec_h0 ec70991_6921_1_10 (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_433 I ec_h0) (ec70991_6921_1_1144 I ec_h0))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2149 :
    Nat :=
  Nat.add ec70991_6921_1_1599 ec70991_6921_1_2027

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2152 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2149

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2153 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n) ec70991_6921_1_4 ec70991_6921_1_469 :=
  fun (n : Real) ↦ ec70991_6921_1_1355 n ec70991_6921_1_4 ec70991_6921_1_707 ec70991_6921_1_469 (ec70991_6921_1_2002 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2163 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1211 ec70991_6921_1_74 ec70991_6921_1_402 :=
  ec70991_6921_1_1384 ec70991_6921_1_74 ec70991_6921_1_699 ec70991_6921_1_402 ec70991_6921_1_2015

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2164 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216 ec70991_6921_1_4 ec70991_6921_1_469 :=
  ec70991_6921_1_1387 ec70991_6921_1_4 ec70991_6921_1_707 ec70991_6921_1_469 ec70991_6921_1_2014

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2172 :
    Nat :=
  Nat.add ec70991_6921_1_1867 ec70991_6921_1_1940

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2182 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (ec70991_6921_1_1159 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70991_6921_1_772 I A C) r (ec70991_6921_1_1029 I A C) (ec70991_6921_1_555 r) (ec70991_6921_1_1159 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR r (ec70991_6921_1_1029 I A C) ec70991_6921_1_155 (ec70991_6921_1_1029 I A C) (ec70991_6921_1_1057 I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2184 :
    Nat :=
  Nat.add ec70991_6921_1_2033 ec70991_6921_1_1792

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2188 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec70991_6921_1_176 (ec70991_6921_1_1402 I A C) ec70991_6921_1_45 ec70991_6921_1_466 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1496 I A C ec70991_6921_1_45 (ec70991_6921_1_270 I A C) ec70991_6921_1_466 (ec70991_6921_1_2071 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2196 :
    Nat :=
  Nat.add ec70991_6921_1_2005 ec70991_6921_1_1929

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2197 :
    Nat :=
  Nat.add ec70991_6921_1_1956 ec70991_6921_1_1991

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2201 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_434 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2202 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_434 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2207 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2208 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2209 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2210 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2211 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2214 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) ec70991_6921_1_211 (ec70991_6921_1_1644 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1815 r I A C ec70991_6921_1_211 (ec70991_6921_1_24 r) (ec70991_6921_1_1644 r I A C) (ec70991_6921_1_1813 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2215 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) ec70991_6921_1_178 ec70991_6921_1_1280 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1804 r I A C ec70991_6921_1_178 (ec70991_6921_1_975 r I A C) ec70991_6921_1_1280 (ec70991_6921_1_1814 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148 ec70991_6921_1_23 ec70991_6921_1_386 :=
  ec70991_6921_1_1333 ec70991_6921_1_23 ec70991_6921_1_91 ec70991_6921_1_386 ec70991_6921_1_2133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2226 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0)) (Nat.add ec70991_6921_1_428 ec70991_6921_1_664) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_156 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70991_6921_1_153 (ec70991_6921_1_1037 I ec_h0) (Nat.add ec70991_6921_1_428 ec70991_6921_1_664) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_156 I ec_h0) (nat_lit 0) (ec70991_6921_1_157 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70991_6921_1_1149 I ec_h0)) (ec70991_6921_1_1151 I ec_h0 (nat_lit 1) (ec70991_6921_1_156 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70991_6921_1_1886 I ec_h0)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2228 :
    Nat :=
  Nat.add ec70991_6921_1_1889 ec70991_6921_1_2075

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2259 :
    Nat :=
  Nat.add ec70991_6921_1_1915 ec70991_6921_1_2100

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1148) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296 (nat_lit 1)) :=
  ec70991_6921_1_1341 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec70991_6921_1_2222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2284 :
    Nat :=
  Nat.add ec70991_6921_1_1883 ec70991_6921_1_2172

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2292 :
    Nat :=
  Nat.add ec70991_6921_1_1753 ec70991_6921_1_2197

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2294 :
    Nat :=
  Nat.add ec70991_6921_1_2152 ec70991_6921_1_2010

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2303 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2312 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_843 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2315 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2320 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2321 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2327 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2329 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2337 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2340 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2341 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2316 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2343 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2349 :
    Nat :=
  Nat.add ec70991_6921_1_2048 ec70991_6921_1_2184

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2359 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) ec70991_6921_1_148 ec70991_6921_1_777 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1804 r I A C ec70991_6921_1_148 ec70991_6921_1_699 ec70991_6921_1_777 (ec70991_6921_1_2215 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2370 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) ec70991_6921_1_120 (ec70991_6921_1_1248 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1815 r I A C ec70991_6921_1_120 (ec70991_6921_1_818 I A C) (ec70991_6921_1_1248 r I A C) (ec70991_6921_1_2214 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2375 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1149 I ec_h0) (Nat.add ec70991_6921_1_318 ec70991_6921_1_354) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_1149 I ec_h0) (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_236 I ec_h0) ec70991_6921_1_318 ec70991_6921_1_354 (ec70991_6921_1_1151 I ec_h0 ec70991_6921_1_10 (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_433 I ec_h0) (ec70991_6921_1_1144 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1149 I ec_h0) (ec70991_6921_1_156 I ec_h0) ec70991_6921_1_220 (nat_lit 2) (ec70991_6921_1_1146 I ec_h0 (nat_lit 1) (ec70991_6921_1_156 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70991_6921_1_1886 I ec_h0))) (ec70991_6921_1_1335 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2379 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_234 (ec70991_6921_1_146 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1154 n I A C) (Nat.add ec70991_6921_1_530 ec70991_6921_1_579) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1167 n I A C ec70991_6921_1_234 (ec70991_6921_1_146 n) ec70991_6921_1_530 ec70991_6921_1_579 (ec70991_6921_1_1155 n I A C ec70991_6921_1_155 ec70991_6921_1_405 (nat_lit 425) (ec70991_6921_1_1143 n I A C ec70991_6921_1_4 ec70991_6921_1_155 (ec70991_6921_1_559 I A C) (ec70991_6921_1_1877 n I A C))) (ec70991_6921_1_1158 n I A C (ec70991_6921_1_33 n) ec70991_6921_1_501 (nat_lit 128) (ec70991_6921_1_1150 n I A C ec70991_6921_1_115 (ec70991_6921_1_33 n) (ec70991_6921_1_796 I A C) (ec70991_6921_1_1152 n I A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2382 :
    Nat :=
  Nat.add ec70991_6921_1_2064 ec70991_6921_1_2259

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2385 :
    Nat :=
  Nat.add ec70991_6921_1_2028 ec70991_6921_1_2292

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2399 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C) ec70991_6921_1_25 ec70991_6921_1_451 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1804 r I A C ec70991_6921_1_25 ec70991_6921_1_266 ec70991_6921_1_451 (ec70991_6921_1_2359 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2405 :
    Nat :=
  Nat.add ec70991_6921_1_2099 ec70991_6921_1_2294

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1385 (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_804) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_6921_1_1385 ec70991_6921_1_804 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_6921_1_1385 ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_534 ec70991_6921_1_447 (ec70991_6921_1_1370 ec70991_6921_1_115 ec70991_6921_1_91 ec70991_6921_1_1034 ec70991_6921_1_1391) (ec70991_6921_1_1381 ec70991_6921_1_4 ec70991_6921_1_707 ec70991_6921_1_469 ec70991_6921_1_2014) ec70991_6921_1_827)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2408 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec70991_6921_1_276 (ec70991_6921_1_1746 r I A C) ec70991_6921_1_78 ec70991_6921_1_439 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1815 r I A C ec70991_6921_1_78 (ec70991_6921_1_975 r I A C) ec70991_6921_1_439 (ec70991_6921_1_2370 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2418 :
    Nat :=
  Nat.add ec70991_6921_1_2228 ec70991_6921_1_2284

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2422 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70991_6921_1_352 (ec70991_6921_1_1748 r I A C)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_352 (nat_lit 1)) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1818 r I A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16948)) (ec70991_6921_1_2399 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2424 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1010 n I A C)) (Nat.add ec70991_6921_1_877 ec70991_6921_1_821) Bool.false → @LE.le.{0} Real Real.instLE ec70991_6921_1_234 (ec70991_6921_1_464 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_341 (ec70991_6921_1_1010 n I A C) (Nat.add ec70991_6921_1_877 ec70991_6921_1_821) ec70991_6921_1_234 (ec70991_6921_1_464 I A C) (Nat.mul (nat_lit 425) ec70991_6921_1_447) (Nat.mul (nat_lit 128) ec70991_6921_1_300) (ec70991_6921_1_1158 n I A C ec70991_6921_1_155 ec70991_6921_1_447 (nat_lit 425) (ec70991_6921_1_1150 n I A C ec70991_6921_1_4 ec70991_6921_1_155 (ec70991_6921_1_559 I A C) (ec70991_6921_1_1877 n I A C))) (ec70991_6921_1_1155 n I A C (ec70991_6921_1_270 I A C) ec70991_6921_1_300 (nat_lit 128) (ec70991_6921_1_1143 n I A C (nat_lit 1) (ec70991_6921_1_270 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec70991_6921_1_2066 n I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2428 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_234 ec70991_6921_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1385 (Nat.add ec70991_6921_1_455 ec70991_6921_1_579) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1385 ec70991_6921_1_234 ec70991_6921_1_170 ec70991_6921_1_455 ec70991_6921_1_579 (ec70991_6921_1_1397 ec70991_6921_1_155 ec70991_6921_1_300 (nat_lit 425) (ec70991_6921_1_1370 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec70991_6921_1_2164)) (ec70991_6921_1_1398 ec70991_6921_1_91 ec70991_6921_1_501 (nat_lit 128) (ec70991_6921_1_1381 ec70991_6921_1_115 ec70991_6921_1_91 ec70991_6921_1_1034 ec70991_6921_1_1391))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2431 :
    Nat :=
  Nat.add ec70991_6921_1_2196 ec70991_6921_1_2349

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2436 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 (ec70991_6921_1_1181 n)) (Nat.add ec70991_6921_1_810 ec70991_6921_1_865) Bool.false → @LE.le.{0} Real Real.instLE ec70991_6921_1_234 (ec70991_6921_1_146 n) :=
  fun (n : Real) ↦ ec70991_6921_1_341 (ec70991_6921_1_1181 n) (Nat.add ec70991_6921_1_810 ec70991_6921_1_865) ec70991_6921_1_234 (ec70991_6921_1_146 n) ec70991_6921_1_419 (Nat.mul (nat_lit 128) ec70991_6921_1_534) (ec70991_6921_1_1365 n ec70991_6921_1_155 ec70991_6921_1_297 (nat_lit 425) (ec70991_6921_1_1347 n (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec70991_6921_1_2153 n))) (ec70991_6921_1_1379 n (ec70991_6921_1_33 n) ec70991_6921_1_534 (nat_lit 128) (ec70991_6921_1_1350 n ec70991_6921_1_115 (ec70991_6921_1_33 n) ec70991_6921_1_1034 (ec70991_6921_1_1353 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2445 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec70991_6921_1_234 ec70991_6921_1_758 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1363 n) (Nat.add ec70991_6921_1_455 ec70991_6921_1_498) Bool.false :=
  fun (n : Real) ↦ ec70991_6921_1_1373 n ec70991_6921_1_234 ec70991_6921_1_758 ec70991_6921_1_455 ec70991_6921_1_498 (ec70991_6921_1_1379 n ec70991_6921_1_155 ec70991_6921_1_300 (nat_lit 425) (ec70991_6921_1_1350 n (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec70991_6921_1_2153 n))) (ec70991_6921_1_1365 n ec70991_6921_1_707 ec70991_6921_1_447 (nat_lit 128) (ec70991_6921_1_1347 n ec70991_6921_1_4 ec70991_6921_1_707 ec70991_6921_1_469 (ec70991_6921_1_2002 n)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 ec70991_6921_1_1216) (Nat.add ec70991_6921_1_839 ec70991_6921_1_859) Bool.false → @LE.le.{0} Real Real.instLE ec70991_6921_1_234 ec70991_6921_1_758 :=
  ec70991_6921_1_341 ec70991_6921_1_1216 (Nat.add ec70991_6921_1_839 ec70991_6921_1_859) ec70991_6921_1_234 ec70991_6921_1_758 ec70991_6921_1_419 (Nat.mul (nat_lit 128) ec70991_6921_1_405) (ec70991_6921_1_1398 ec70991_6921_1_155 ec70991_6921_1_297 (nat_lit 425) (ec70991_6921_1_1381 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec70991_6921_1_2164)) (ec70991_6921_1_1397 ec70991_6921_1_707 ec70991_6921_1_405 (nat_lit 128) (ec70991_6921_1_1370 ec70991_6921_1_4 ec70991_6921_1_707 ec70991_6921_1_469 ec70991_6921_1_2014)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2458 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 162864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 162864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2459 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 162864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 162864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2460 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 162864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 162864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2461 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2462 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2463 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2464 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2465 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2466 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2467 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2468 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2469 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2470 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2471 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2457 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2475 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_270 I A C) ec70991_6921_1_1573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (ec70991_6921_1_270 I A C)) (Nat.mul n_1 ec70991_6921_1_1573) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2466 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1573

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2482 :
    Nat :=
  Nat.add ec70991_6921_1_2382 ec70991_6921_1_2405

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2490 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_791 (ec70991_6921_1_2263 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_791 ec70991_6921_1_97 (ec70991_6921_1_2263 r n I A C) (ec70991_6921_1_2303 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2517 :
    Nat :=
  Nat.add ec70991_6921_1_2385 ec70991_6921_1_2431

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2563 :
    Nat :=
  Nat.add ec70991_6921_1_2418 ec70991_6921_1_2482

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2565 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_750 (ec70991_6921_1_2236 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_750 ec70991_6921_1_98 (ec70991_6921_1_2236 r n I A C) (ec70991_6921_1_2490 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2579 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_721 (ec70991_6921_1_2213 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_721 ec70991_6921_1_91 (ec70991_6921_1_2213 r n I A C) (ec70991_6921_1_2565 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2583 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_1101 (ec70991_6921_1_2450 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_1101 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2450 r n I ec_h0 A C) (ec70991_6921_1_2461 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2587 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_670 (ec70991_6921_1_2191 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_670 (ec70991_6921_1_33 n) (ec70991_6921_1_2191 r I A C) (ec70991_6921_1_2579 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2598 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_638 (ec70991_6921_1_2142 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_638 ec70991_6921_1_707 (ec70991_6921_1_2142 r I A C) (ec70991_6921_1_2587 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2606 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_594 (ec70991_6921_1_2081 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_594 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2081 r I A C) (ec70991_6921_1_2598 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2608 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_1076 (ec70991_6921_1_2444 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_1076 (ec70991_6921_1_825 I A C) (ec70991_6921_1_2444 r n I ec_h0 A C) (ec70991_6921_1_2583 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2615 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_514 (ec70991_6921_1_1980 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_514 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1980 r I A C) (ec70991_6921_1_2606 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2619 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)) (ec70991_6921_1_270 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_843 ec70991_6921_1_408) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2312 r n I A C ec70991_6921_1_408 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1903 r I A C) (ec70991_6921_1_2615 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2620 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_408 (ec70991_6921_1_1903 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_408 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1903 r I A C) (ec70991_6921_1_2615 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2627 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_317 (ec70991_6921_1_1849 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_317 (ec70991_6921_1_24 r) (ec70991_6921_1_1849 r I A C) (ec70991_6921_1_2620 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2629 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_1052 (ec70991_6921_1_2437 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_1052 (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_2437 r n I ec_h0 A C) (ec70991_6921_1_2608 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2635 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_175 (ec70991_6921_1_1597 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_175 (ec70991_6921_1_818 I A C) (ec70991_6921_1_1597 r I A C) (ec70991_6921_1_2627 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2642 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_154 ec70991_6921_1_1055 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_154 (ec70991_6921_1_975 r I A C) ec70991_6921_1_1055 (ec70991_6921_1_2635 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2648 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_843 ec70991_6921_1_49) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2312 r n I A C ec70991_6921_1_49 ec70991_6921_1_699 ec70991_6921_1_453 (ec70991_6921_1_2642 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2650 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) ec70991_6921_1_49 ec70991_6921_1_453 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2315 r n I A C ec70991_6921_1_49 ec70991_6921_1_699 ec70991_6921_1_453 (ec70991_6921_1_2642 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2651 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_989 (ec70991_6921_1_2416 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_989 (ec70991_6921_1_1263 I ec_h0 A C) (ec70991_6921_1_2416 r n I ec_h0 A C) (ec70991_6921_1_2629 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2658 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_826 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_947) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_947 (ec70991_6921_1_826 I A C) (ec70991_6921_1_2404 r n I ec_h0 A C) (ec70991_6921_1_2651 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2659 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_947 (ec70991_6921_1_2404 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_947 (ec70991_6921_1_826 I A C) (ec70991_6921_1_2404 r n I ec_h0 A C) (ec70991_6921_1_2651 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2660 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_826 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_947) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_947 (ec70991_6921_1_826 I A C) (ec70991_6921_1_2404 r n I ec_h0 A C) (ec70991_6921_1_2651 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2667 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2043) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_2043 Bool.false (nat_lit 255) (ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_825 I A C) (ec70991_6921_1_820 I A C) ec70991_6921_1_1649 ec70991_6921_1_1665 (ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_1076 (ec70991_6921_1_825 I A C) (ec70991_6921_1_2444 r n I ec_h0 A C) (ec70991_6921_1_2583 r n I ec_h0 A C)) (ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_1101 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2450 r n I ec_h0 A C) (ec70991_6921_1_2461 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70991_6921_1_780 I A C) (ec70991_6921_1_781 I A C) (ec70991_6921_1_365 I A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2707 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_24 r) ec70991_6921_1_1465 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_826 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1587 ec70991_6921_1_1465) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2467 r n I ec_h0 A C (ec70991_6921_1_826 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1587 ec70991_6921_1_1465 (ec70991_6921_1_2660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2708 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_403 I A C) ec70991_6921_1_1591 → @Eq.{1} Real (ec70991_6921_1_826 I A C) (ec70991_6921_1_403 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1582 ec70991_6921_1_1591) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_826 I A C) (ec70991_6921_1_403 I A C) ec70991_6921_1_1582 ec70991_6921_1_1591 (ec70991_6921_1_2658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2716 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2184 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2048 ec70991_6921_1_2184) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2048 ec70991_6921_1_2184 Bool.false Bool.false (ec70991_6921_1_2667 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2720 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_270 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_932) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_932 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2397 r n I ec_h0 A C) (ec70991_6921_1_2659 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2721 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_932 (ec70991_6921_1_2397 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_932 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2397 r n I ec_h0 A C) (ec70991_6921_1_2659 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2722 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_270 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_932) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_932 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2397 r n I ec_h0 A C) (ec70991_6921_1_2659 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2748 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_825 I A C)) (Nat.add ec70991_6921_1_1628 ec70991_6921_1_1656) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2467 r n I ec_h0 A C (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_825 I A C) ec70991_6921_1_1628 ec70991_6921_1_1656 (ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_1052 (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_2437 r n I ec_h0 A C) (ec70991_6921_1_2608 r n I ec_h0 A C)) (ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_1076 (ec70991_6921_1_825 I A C) (ec70991_6921_1_2444 r n I ec_h0 A C) (ec70991_6921_1_2583 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2756 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19) (ec70991_6921_1_270 I A C))) (Nat.mul (nat_lit 19) ec70991_6921_1_1572) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2471 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1572 (nat_lit 19) (ec70991_6921_1_2722 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2757 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 3) ec70991_6921_1_1573) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2475 r n I ec_h0 A C (nat_lit 3) (ec70991_6921_1_2720 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2758 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 4) ec70991_6921_1_1573) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2475 r n I ec_h0 A C (nat_lit 4) (ec70991_6921_1_2720 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2771 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_982 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_888) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_888 (ec70991_6921_1_982 r I A C) (ec70991_6921_1_2378 r n I ec_h0 A C) (ec70991_6921_1_2721 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2772 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_982 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_888) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_888 (ec70991_6921_1_982 r I A C) (ec70991_6921_1_2378 r n I ec_h0 A C) (ec70991_6921_1_2721 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2773 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_888 (ec70991_6921_1_2378 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_888 (ec70991_6921_1_982 r I A C) (ec70991_6921_1_2378 r n I ec_h0 A C) (ec70991_6921_1_2721 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2783 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1460 → @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1594 ec70991_6921_1_1460) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C (ec70991_6921_1_429 I A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1594 ec70991_6921_1_1460 (ec70991_6921_1_2756 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2805 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_905 r I A C) ec70991_6921_1_1952 → @Eq.{1} Real (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1556 ec70991_6921_1_1952) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) ec70991_6921_1_1556 ec70991_6921_1_1952 (ec70991_6921_1_2772 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2810 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_832 (ec70991_6921_1_2348 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_832 (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_2348 r n I ec_h0 A C) (ec70991_6921_1_2773 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2811 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1212 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_832) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_832 (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_2348 r n I ec_h0 A C) (ec70991_6921_1_2773 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2812 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_1212 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_832) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_832 (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_2348 r n I ec_h0 A C) (ec70991_6921_1_2773 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2830 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_982 r I A C) ec70991_6921_1_1553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) (Nat.add ec70991_6921_1_1545 ec70991_6921_1_1553) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2467 r n I ec_h0 A C (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C) ec70991_6921_1_1545 ec70991_6921_1_1553 (ec70991_6921_1_2812 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2831 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_1263 I ec_h0 A C) ec70991_6921_1_1600 → @Eq.{1} Real (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_1263 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1542 ec70991_6921_1_1600) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_1263 I ec_h0 A C) ec70991_6921_1_1542 ec70991_6921_1_1600 (ec70991_6921_1_2811 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2841 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_1699 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_805) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_805 (ec70991_6921_1_1699 r I ec_h0 A C) (ec70991_6921_1_2232 r n I ec_h0 A C) (ec70991_6921_1_2810 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2842 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_805 (ec70991_6921_1_2232 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_805 (ec70991_6921_1_1699 r I ec_h0 A C) (ec70991_6921_1_2232 r n I ec_h0 A C) (ec70991_6921_1_2810 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2843 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1699 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_805) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_805 (ec70991_6921_1_1699 r I ec_h0 A C) (ec70991_6921_1_2232 r n I ec_h0 A C) (ec70991_6921_1_2810 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2861 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1673 ec70991_6921_1_1589) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) ec70991_6921_1_1673 ec70991_6921_1_1589 (ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_1101 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2450 r n I ec_h0 A C) (ec70991_6921_1_2461 r n I ec_h0 A C)) (ec70991_6921_1_2757 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2875 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_761 (ec70991_6921_1_2198 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_761 ec70991_6921_1_97 (ec70991_6921_1_2198 r n I ec_h0 A C) (ec70991_6921_1_2842 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2876 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_761) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_761 ec70991_6921_1_97 (ec70991_6921_1_2198 r n I ec_h0 A C) (ec70991_6921_1_2842 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2877 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_761) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_761 ec70991_6921_1_97 (ec70991_6921_1_2198 r n I ec_h0 A C) (ec70991_6921_1_2842 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2878 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) ec70991_6921_1_1967 → @Eq.{1} Real (ec70991_6921_1_1699 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1526 ec70991_6921_1_1967) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_1699 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) ec70991_6921_1_1526 ec70991_6921_1_1967 (ec70991_6921_1_2843 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2905 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_6921_1_97) (Nat.mul (nat_lit 256) ec70991_6921_1_1495) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2466 r n I ec_h0 A C ec70991_6921_1_97 ec70991_6921_1_1495 (nat_lit 256) (ec70991_6921_1_2877 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2910 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_717) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_717 ec70991_6921_1_91 (ec70991_6921_1_2185 r n I ec_h0 A C) (ec70991_6921_1_2875 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2911 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_717) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_717 ec70991_6921_1_91 (ec70991_6921_1_2185 r n I ec_h0 A C) (ec70991_6921_1_2875 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2912 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_717 (ec70991_6921_1_2185 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_717 ec70991_6921_1_91 (ec70991_6921_1_2185 r n I ec_h0 A C) (ec70991_6921_1_2875 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2924 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_707 ec70991_6921_1_1322 → @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1487 ec70991_6921_1_1322) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1487 ec70991_6921_1_1322 (ec70991_6921_1_2910 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2925 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_24 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_667) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_667 (ec70991_6921_1_24 r) (ec70991_6921_1_2150 r n I ec_h0 A C) (ec70991_6921_1_2912 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2926 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_24 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_667) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_667 (ec70991_6921_1_24 r) (ec70991_6921_1_2150 r n I ec_h0 A C) (ec70991_6921_1_2912 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2927 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_667 (ec70991_6921_1_2150 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_667 (ec70991_6921_1_24 r) (ec70991_6921_1_2150 r n I ec_h0 A C) (ec70991_6921_1_2912 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2946 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_816 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_629) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_629 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2086 r n I ec_h0 A C) (ec70991_6921_1_2927 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2947 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_629 (ec70991_6921_1_2086 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_629 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2086 r n I ec_h0 A C) (ec70991_6921_1_2927 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2948 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_816 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_629) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_629 (ec70991_6921_1_816 I A C) (ec70991_6921_1_2086 r n I ec_h0 A C) (ec70991_6921_1_2927 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2966 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1263 I ec_h0 A C) (ec70991_6921_1_713 I ec_h0 (ec70991_6921_1_825 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1599 ec70991_6921_1_2027) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_1263 I ec_h0 A C) (ec70991_6921_1_713 I ec_h0 (ec70991_6921_1_825 I A C)) ec70991_6921_1_1599 ec70991_6921_1_2027 (ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_989 (ec70991_6921_1_1263 I ec_h0 A C) (ec70991_6921_1_2416 r n I ec_h0 A C) (ec70991_6921_1_2629 r n I ec_h0 A C)) (ec70991_6921_1_2748 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2969 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_24 r)) ec70991_6921_1_1473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1455 ec70991_6921_1_1473) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2464 r n I ec_h0 A C (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1455 ec70991_6921_1_1473 (ec70991_6921_1_2946 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2970 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_33 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_588) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_588 (ec70991_6921_1_33 n) (ec70991_6921_1_2057 r I ec_h0 A C) (ec70991_6921_1_2947 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2971 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_588 (ec70991_6921_1_2057 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_588 (ec70991_6921_1_33 n) (ec70991_6921_1_2057 r I ec_h0 A C) (ec70991_6921_1_2947 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2972 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_33 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_588) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_588 (ec70991_6921_1_33 n) (ec70991_6921_1_2057 r I ec_h0 A C) (ec70991_6921_1_2947 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2986 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_270 I A C) ec70991_6921_1_1573 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1421 ec70991_6921_1_1573) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2465 r n I ec_h0 A C (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) ec70991_6921_1_1421 ec70991_6921_1_1573 (ec70991_6921_1_2972 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2987 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_548 (ec70991_6921_1_1927 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_548 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1927 I ec_h0) (ec70991_6921_1_2971 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2988 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_979 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_548) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_548 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1927 I ec_h0) (ec70991_6921_1_2971 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2989 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_979 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_548) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_548 (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1927 I ec_h0) (ec70991_6921_1_2971 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2993 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_826 I A C) (ec70991_6921_1_403 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1582 ec70991_6921_1_1591) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2708 r n I ec_h0 A C (ec70991_6921_1_2758 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2998 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_1263 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1542 ec70991_6921_1_1600) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2831 r n I ec_h0 A C (ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_989 (ec70991_6921_1_1263 I ec_h0 A C) (ec70991_6921_1_2416 r n I ec_h0 A C) (ec70991_6921_1_2629 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3000 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1542 ec70991_6921_1_1600) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2998 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70991_6921_1_1177 I ec_h0 A C) (ec70991_6921_1_1235 I ec_h0 A C) (ec70991_6921_1_1038 I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3001 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_390) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_390 ec70991_6921_1_707 (ec70991_6921_1_1766 I ec_h0) (ec70991_6921_1_2987 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3002 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_390 (ec70991_6921_1_1766 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_390 ec70991_6921_1_707 (ec70991_6921_1_1766 I ec_h0) (ec70991_6921_1_2987 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3003 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_707) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_390) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_390 ec70991_6921_1_707 (ec70991_6921_1_1766 I ec_h0) (ec70991_6921_1_2987 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3007 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_1699 r I ec_h0 A C) ec70991_6921_1_1530 → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1699 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1376 ec70991_6921_1_1530) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2469 r n I ec_h0 A C (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1699 r I ec_h0 A C) ec70991_6921_1_1376 ec70991_6921_1_1530 (ec70991_6921_1_2988 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3015 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1983) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1983 Bool.false (nat_lit 255) (ec70991_6921_1_3000 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3019 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_314) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_314 ec70991_6921_1_98 (ec70991_6921_1_1658 I ec_h0) (ec70991_6921_1_3002 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3020 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_314 (ec70991_6921_1_1658 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_314 ec70991_6921_1_98 (ec70991_6921_1_1658 I ec_h0) (ec70991_6921_1_3002 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3021 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_314) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_314 ec70991_6921_1_98 (ec70991_6921_1_1658 I ec_h0) (ec70991_6921_1_3002 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3025 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_33 n) ec70991_6921_1_1431 → @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1340 ec70991_6921_1_1431) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2465 r n I ec_h0 A C ec70991_6921_1_707 (ec70991_6921_1_33 n) ec70991_6921_1_1340 ec70991_6921_1_1431 (ec70991_6921_1_3003 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3033 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_98)) (Nat.mul (nat_lit 1) ec70991_6921_1_1303) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2471 r n I ec_h0 A C ec70991_6921_1_98 ec70991_6921_1_1303 (nat_lit 1) (ec70991_6921_1_3021 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3037 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_262 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_216) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_216 (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_1509 I ec_h0) (ec70991_6921_1_3020 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3038 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_262 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_216) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_216 (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_1509 I ec_h0) (ec70991_6921_1_3020 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3039 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_216 (ec70991_6921_1_1509 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_216 (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_1509 I ec_h0) (ec70991_6921_1_3020 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3048 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_738 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_128) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_128 (ec70991_6921_1_738 I ec_h0) ec70991_6921_1_1047 (ec70991_6921_1_3039 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3049 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (ec70991_6921_1_738 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_128) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_128 (ec70991_6921_1_738 I ec_h0) ec70991_6921_1_1047 (ec70991_6921_1_3039 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3050 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_128 ec70991_6921_1_1047 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_128 (ec70991_6921_1_738 I ec_h0) ec70991_6921_1_1047 (ec70991_6921_1_3039 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3051 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) ec70991_6921_1_1500 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1338 ec70991_6921_1_1500) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2464 r n I ec_h0 A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1338 ec70991_6921_1_1500 (ec70991_6921_1_3033 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3052 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_98 ec70991_6921_1_1299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_262 I ec_h0) ec70991_6921_1_98) (Nat.add ec70991_6921_1_1269 ec70991_6921_1_1299) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2467 r n I ec_h0 A C (ec70991_6921_1_262 I ec_h0) ec70991_6921_1_98 ec70991_6921_1_1269 ec70991_6921_1_1299 (ec70991_6921_1_3038 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3053 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_33 n) ec70991_6921_1_1431 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1274 ec70991_6921_1_1431) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2465 r n I ec_h0 A C (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_33 n) ec70991_6921_1_1274 ec70991_6921_1_1431 (ec70991_6921_1_3037 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3064 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 ec70991_6921_1_65) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C ec70991_6921_1_65 ec70991_6921_1_699 ec70991_6921_1_391 (ec70991_6921_1_3050 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3065 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 ec70991_6921_1_65) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_65 ec70991_6921_1_699 ec70991_6921_1_391 (ec70991_6921_1_3050 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3066 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C) ec70991_6921_1_65 ec70991_6921_1_391 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2459 r n I ec_h0 A C ec70991_6921_1_65 ec70991_6921_1_699 ec70991_6921_1_391 (ec70991_6921_1_3050 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3068 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_542 I ec_h0) ec70991_6921_1_1797 → @Eq.{1} Real (ec70991_6921_1_738 I ec_h0) (ec70991_6921_1_542 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1236 ec70991_6921_1_1797) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_738 I ec_h0) (ec70991_6921_1_542 I ec_h0) ec70991_6921_1_1236 ec70991_6921_1_1797 (ec70991_6921_1_3048 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3069 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) (Nat.add ec70991_6921_1_1545 ec70991_6921_1_1553) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2830 r n I ec_h0 A C (ec70991_6921_1_2771 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3080 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1132 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2460 r n I ec_h0 A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 162864)) (ec70991_6921_1_3066 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3081 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 162864) ec70991_6921_1_1132 (ec70991_6921_1_2454 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1132 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2458 r n I ec_h0 A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 162864)) (ec70991_6921_1_3066 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3084 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_6921_1_699)) (Nat.mul (nat_lit 594) ec70991_6921_1_1185) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2471 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_1185 (nat_lit 594) (ec70991_6921_1_3065 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3085 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_98 ec70991_6921_1_1299 → @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1185 ec70991_6921_1_1299) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1185 ec70991_6921_1_1299 (ec70991_6921_1_3065 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3093 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_699 ec70991_6921_1_1189 → @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1168 ec70991_6921_1_1189) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_1168 ec70991_6921_1_1189 (ec70991_6921_1_3081 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3098 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_163 ec70991_6921_1_1524 → @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1242 ec70991_6921_1_1524) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2465 r n I ec_h0 A C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1242 ec70991_6921_1_1524 (ec70991_6921_1_3084 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3100 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_826 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1587 ec70991_6921_1_1465) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2707 r n I ec_h0 A C (ec70991_6921_1_2925 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3110 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1160) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2469 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_1160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_2457 r n I ec_h0 A C)) (ec70991_6921_1_3080 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3111 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1160) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3110 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3129 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 9093)) ec70991_6921_1_1196) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1196 Bool.true (nat_lit 9093) (ec70991_6921_1_3111 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3153 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1594 ec70991_6921_1_1460) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2783 r n I ec_h0 A C (ec70991_6921_1_2948 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3155 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1421 ec70991_6921_1_1573) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2986 r n I ec_h0 A C (ec70991_6921_1_2720 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3161 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_738 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1617 ec70991_6921_1_1231) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2470 r n I ec_h0 A C (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_738 I ec_h0) ec70991_6921_1_1617 ec70991_6921_1_1231 (ec70991_6921_1_2458 r n I ec_h0 A C ec70991_6921_1_1052 (ec70991_6921_1_697 I ec_h0) (ec70991_6921_1_2437 r n I ec_h0 A C) (ec70991_6921_1_2608 r n I ec_h0 A C)) (ec70991_6921_1_3049 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3164 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1617 ec70991_6921_1_1231) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3161 r n I ec_h0 A C (ec70991_6921_1_1253 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3180 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1918) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1918 Bool.false (nat_lit 255) (ec70991_6921_1_3164 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3238 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1699 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1376 ec70991_6921_1_1530) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3007 r n I ec_h0 A C (ec70991_6921_1_2841 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3255 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1455 ec70991_6921_1_1473) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2969 r n I ec_h0 A C (ec70991_6921_1_2926 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3267 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1383 → @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1893 ec70991_6921_1_1383) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C (ec70991_6921_1_902 r I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1893 ec70991_6921_1_1383 (ec70991_6921_1_3255 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3278 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1487 ec70991_6921_1_1322) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2924 r n I ec_h0 A C (ec70991_6921_1_3001 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3279 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1487 ec70991_6921_1_1322) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3278 r n I ec_h0 A C ec70991_6921_1_827

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3295 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1338 ec70991_6921_1_1500) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3051 r n I ec_h0 A C (ec70991_6921_1_2876 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3298 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1556 ec70991_6921_1_1952) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2805 r n I ec_h0 A C (ec70991_6921_1_3100 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3299 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_1879) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1879 Bool.false (nat_lit 2815) (ec70991_6921_1_3279 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3311 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_91 ec70991_6921_1_1491 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1885 ec70991_6921_1_1491) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2468 r n I ec_h0 A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1885 ec70991_6921_1_1491 (ec70991_6921_1_3295 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3313 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1699 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1212 I ec_h0 A C) (ec70991_6921_1_982 r I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1526 ec70991_6921_1_1967) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2878 r n I ec_h0 A C (ec70991_6921_1_3069 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3316 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2075 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1889 ec70991_6921_1_2075) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_1889 ec70991_6921_1_2075 Bool.false Bool.false (ec70991_6921_1_3299 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3332 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1340 ec70991_6921_1_1431) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3025 r n I ec_h0 A C (ec70991_6921_1_2970 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3345 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1242 ec70991_6921_1_1524) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3098 r n I ec_h0 A C (ec70991_6921_1_2905 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3346 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1242 ec70991_6921_1_1524) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3345 r n I ec_h0 A C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3351 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_262 I ec_h0) (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1274 ec70991_6921_1_1431) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3053 r n I ec_h0 A C (ec70991_6921_1_2970 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3358 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 10)) ec70991_6921_1_1873) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1873 Bool.false (nat_lit 10) (ec70991_6921_1_3346 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3365 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1883 ec70991_6921_1_2172) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_1883 ec70991_6921_1_2172 Bool.false Bool.false (ec70991_6921_1_3358 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3379 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2457 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_262 I ec_h0) ec70991_6921_1_98) (Nat.add ec70991_6921_1_1269 ec70991_6921_1_1299) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3052 r n I ec_h0 A C (ec70991_6921_1_3019 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3390 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1185 ec70991_6921_1_1299) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3085 r n I ec_h0 A C (ec70991_6921_1_3019 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3391 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1185 ec70991_6921_1_1299) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3390 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3396 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2559)) ec70991_6921_1_1779) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1779 Bool.false (nat_lit 2559) (ec70991_6921_1_3391 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3411 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1168 ec70991_6921_1_1189) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3093 r n I ec_h0 A C (ec70991_6921_1_3064 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3412 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1168 ec70991_6921_1_1189) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3411 r n I ec_h0 A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3418 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 9093)) ec70991_6921_1_1739) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1739 Bool.false (nat_lit 9093) (ec70991_6921_1_3412 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3423 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1753 ec70991_6921_1_2197) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_1753 ec70991_6921_1_2197 Bool.false Bool.false (ec70991_6921_1_3418 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3446 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1885 ec70991_6921_1_1491) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3311 r n I ec_h0 A C (ec70991_6921_1_2911 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3447 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1885 ec70991_6921_1_1491) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3446 r n I ec_h0 A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3456 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_2067) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_2067 Bool.false (nat_lit 2815) (ec70991_6921_1_3447 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3465 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1893 ec70991_6921_1_1383) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3267 r n I ec_h0 A C (ec70991_6921_1_2989 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3557 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_738 I ec_h0) (ec70991_6921_1_542 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1236 ec70991_6921_1_1797) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3068 r n I ec_h0 A C (ec70991_6921_1_3379 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3600 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1889 ec70991_6921_1_2075) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3316 r n I ec_h0 A C (ec70991_6921_1_3456 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3601 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2228 ec70991_6921_1_2284) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2228 ec70991_6921_1_2284 Bool.false Bool.false (ec70991_6921_1_3600 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3657 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2209 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3659 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_434 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2202 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3661 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_434 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2201 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3662 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2208 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3663 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2203 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2207 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3728 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1177 I ec_h0 A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_1177 I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1180 I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3729 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) (ec70991_6921_1_1159 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2182 r I A C

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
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

@[reducible] noncomputable def ec99356_1262_1_96 :
    Nat :=
  ec99356_1262_1_75 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_FormsSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf of differential forms

For `D : DiffSh P`, `D.cdga` has stalks the corresponding de Rham CDGAs.
The sheets are constructed here by the coalgebra method (the universal
property lifts the necessary coaction from generators). The characterization
is regularity of the generators. We give a universal property to map to
other CDGA sheaves; in particular we get functoriality via `Allows`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X}
variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

/-! ## Construction via coalgebras -/

open Site (G)

variable (D)

section

instance instAdditiveCarrierStalkCDGASheets : D.sheets.Additive := D.cdga.additive

/-! ## Universal property -/

/-! ## Pieces as modules -/

end

end OAI.NumberTheory.Transcendence.DiffSh
end
end


