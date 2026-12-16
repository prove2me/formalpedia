-- Prove2me | Definitions.hex_2e.hex_84.Def_OAIQ844VE129
-- name    : OAIQ844VE129
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:47.943941+00:00
-- url     : https://prove2.me/theorems/2e849f35-dfac-5dd5-8780-108fef713e65
-- title:
--   Definitions bundle OAIQ844VE129 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 928 declarations of OpenAI's Lean: 824 definitions and 104 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_0`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_162` and 784 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AmbientJets`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AmbientJets.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_JetRepresentatives`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/JetRepresentatives.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`EffectiveVojta_Jacobian_WittHomogenization`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittHomogenization.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Vojta_Geometry_Jacobian_WittRetraction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE108`, `OAIQ844VE110`, `OAIQ844VE111` and `OAIQ844VE112` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE147`, `OAIQ844VE148`, `OAIQ844VE149`, `OAIQ844VE150`, `OAIQ844VE151` and `OAIQ844VE152`.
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
import Mathlib.Data.ZMod.Units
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
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.RingTheory.PrincipalIdealDomain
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
import Definitions.hex_2d.hex_6d.Def_OAIQ844VE108
import Definitions.hex_54.hex_ca.Def_OAIQ844VE110
import Definitions.hex_b0.hex_f0.Def_OAIQ844VE111
import Definitions.hex_32.hex_5f.Def_OAIQ844VE112

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "P" => WP σ s k

/-! ## Taylor through weight b with cleared scalar denominator -/

/-! ## Integer correction polynomials -/

variable [NeZero s]

/-- Bounded-degree inverse multiplier in Witt vectors, using nilpotence. -/
lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    ∃ w : W p s P,
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let d : W p s P := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]

/-- Rational-retraction lemma.

Suppose `Q * f(corrected)` equals `G` on the Z-unit locus, where
`corrected` means adding E/Z to the ambient Witt tuple.
Then there is an ambient polynomial R such that at every k-valued point
there with E = 0, `Q * R` equals `Z₀^(s*⌊b⌋₊) * G` through jets of
weight b. The cost in row degrees for R over f is O(s * ⌊b⌋). -/
theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : P}
    (hfg : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra k T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    ∃ R : P,
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s k, IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittHomogenization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma multiplier (w : σ) :
    ∃ v : W p s (WP σ s k),
      (∀ h : σ → ℝ, 0 ≤ h w → WDeg (scaledWt p h) (s * h w) v) ∧
      v * wx w = W.teich (X (w, 0) ^ s) := by
  obtain ⟨v, hv, he⟩ := exists_multiplier (p := p) (s := s)
    (Z := X ()) (C := 1) (Deg.X le_rfl)
  let j := Prod.map (fun _ : Unit => w) (@id (Fin s))
  refine ⟨W.map (rename j) v, fun h hh => ?_, ?_⟩
  · have hv' : WDeg (wt p) s v := hv.mono (by rw [mul_one]; exact sub_le_self _ zero_le_one)
    rw [mul_comm]
    intro i
    exact (hv'.scaled hh i).rename fun _ => le_rfl
  · rw [aeval_X, basePoly, aeval_X] at he
    have hr : W.map (rename (R := k) j) (wx (p := p) ()) = wx w := by
      ext i : 1
      simp [j]
    rw [mul_comm, ← hr, ← map_mul, he, W.map_teich, map_pow, rename_X]
    rfl

/-- Homogenize the right set of rows, using a new Witt row w (or any row).
Degree bound: add the cost of w₀^(s*L). -/
theorem homogenize {I J : Type} {f : WP (I ⊕ J) s k} {L : ℕ} (hf : Deg (wt p) L f)
    (x : I → σ) (y : J → σ) (w : σ) :
    ∃ g : WP σ s k,
      (∀ (h : σ → ℝ) (B : ℝ), 0 ≤ h w →
        Deg (scaledWt p (h ∘ Sum.elim x y)) B f →
        Deg (scaledWt p h) (B + L * (s * h w)) g) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (a : σ → W p s R) (b : J → W p s R),
        (∀ i, a (y i) = a w * b i) →
        waeval a g = W.base (a w) ^ (s * L) * waeval (Sum.elim (a ∘ x) b) f := by
  obtain ⟨v, hv, he⟩ := multiplier (p := p) (s := s) w
  let d : WP σ s k := X (w, 0) ^ s
  obtain ⟨g, hg, heq⟩ := clearEval hf d
    (Sum.elim (fun i => W.teich d * wx (x i)) (fun i => v * wx (y i)))
  refine ⟨g, ?_, ?_⟩
  · intro h B hh hf'
    have hd : Deg (scaledWt p h) (s * h w) d := (Deg.X (by simp [scaledWt, wt])).pow _
    refine hg _ _ _ _ hf' hd ?_
    intro i
    rw [add_comm]
    cases i
    · exact (WDeg.teich hd).mul WDeg.wx_scaled
    · exact (hv h hh).mul WDeg.wx_scaled
  · intro R _ _ a b hb
    have hvw : W.map (waeval a) v * a w = W.teich (waeval a d) := by
      rw [← map_waeval_wx (R := k) a w, ← map_mul, he, W.map_teich]
    rw [heq R _ (Sum.elim (a ∘ x) b)]
    · unfold d
      rw [map_pow, waeval_X, pow_mul]
      rfl
    · rintro (i | i)
      · rw [Sum.elim_inl, map_mul, W.map_teich, map_waeval_wx]; rfl
      · rw [Sum.elim_inr, map_mul, map_waeval_wx, hb, ← mul_assoc, hvw]; rfl

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AmbientJets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ} {F : WP I (m + 1) (ZMod p)}
variable {n δ : ℝ}
local notation "τ" => I ⊕ Option I
local notation "ix" => (Sum.inl : I → τ)
local notation "iy" => (fun i : I => Sum.inr (some i) : I → τ)
local notation "iw" => (Sum.inr none : τ)

open Ambient (basePoly waeval_basePoly)
variable [DecidableEq I]
local notation "J" => clearedJacobian Z N
local notation "Zd" => rename ix Z
local notation "Zb" => basePoly p s Zd
local notation "Zfactor" => (Zb ^ denominatorExponent I T)
local notation "factor" =>
  ((X (iw, 0) : WP τ s k) ^ homogenizingExponent I m T * basePoly p s (rename ix J) ^ T)

-- The homogenized representative becomes exact after rational correction.
lemma prepare (δ1 : δ ≤ 1) (hf : ChartRep Z N δ D F) :
    ∃ g : WP τ s k,
      (∀ h : τ → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h)
          (((δ + (1 + δ) * ∑ i, h (iy i)) * T + homogenizingExponent I m T * h iw) * P) g) ∧
      ∀ (R : Type) [CommRing R] [CharP R p] [Algebra k R] (a c : τ → W p s R),
        IsUnit (W.base (aeval a Zd)) →
        (∀ j, aeval a Zd * c j = aeval a (err Z N j)) →
        waeval a (Zfactor ^ P) * waeval (a + c) g =
          waeval a (factor ^ P * rename (Prod.map ix id) F) := by
  let L := ((1 + 2 * Fintype.card I) * T) * P
  obtain ⟨f, -, hx, hy, hf⟩ := hf
  have d : Deg (wt p) L f := by
    rw [← scaledWt_one]
    refine (charge hx hy 1 zero_le_one le_rfl).mono ?_
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    unfold L
    rw [mul_assoc]
    push_cast
    gcongr
    linarith only [δ1]
  obtain ⟨g, hg, he⟩ := homogenize d ix iy iw
  refine ⟨g, fun h h0 h1 => ?_, ?_⟩
  · refine (hg h _ (h0 _) (charge hx hy _ (fun _ => h0 _) (fun _ => h1 _))).mono ?_
    simp only [Function.comp_apply, Sum.elim_inr, L, homogenizingExponent, Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro R _ _ _ a c hu hc
    rw [aeval_rename] at hu hc
    obtain ⟨hx', hw, b, hb, hn⟩ := correct a c ((W.isUnit_iff _).mpr hu) hc
    rw [← hw] at hb
    rw [he R _ b hb, hx', hw]
    simp only [map_pow, map_mul, waeval_basePoly, aeval_rename, waeval_reindex, waeval_X, mul_pow,
      ← pow_mul]
    rw [denominatorExponent, mul_assoc (2 * _), mul_left_comm, hf R _ _ hu hn, ← mul_assoc,
      show s * L = homogenizingExponent I m T * P by rw [homogenizingExponent, mul_assoc]]
    rfl

-- Retraction gives a representative for the jets instead of exact values.
lemma on_chart (δ1 : δ ≤ 1) (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i))
    (hf : ChartRep Z N δ D F) :
    ∃ g : WP τ s k,
      (∀ h : τ → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (iy i)) (h iw) * P) g) ∧
      ∀ a : τ → ℤ,
        let e := eval (a ∘ ix)
        (e Z : k) ≠ 0 →
        (∀ i, e (N i) * a iw = e Z * a (iy i)) →
        Jet (fun j => (a j : W p s k)) (3 * (P : ℝ) / 4)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a iw) * e J ^ T : ℤ) * rename (Prod.map ix id) F) := by
  obtain ⟨g₀, hg₀, heq⟩ := prepare δ1 hf
  have dz : Deg 1 (n + 1) Zd :=
    (hz.mono (le_add_of_nonneg_right zero_le_one)).rename (fun _ => le_rfl)
  obtain ⟨g, hg, hj⟩ := Ambient.retract dz (err_deg hz hn) heq P
  rw [Nat.floor_natCast] at hg hj
  refine ⟨g, fun h h0 h1 => (hg h h0 h1 _ (hg₀ h h0 h1)).mono ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, weightedDegreeCost, mul_comm (P : ℝ), ← add_mul]
  intro a e hu ha
  let z := fun j => (a j : W p s k)
  have haz : IsUnit (W.base (aeval z Zd)) := by
    rw [Ambient.zEval, eval_rename, map_intCast]
    exact isUnit_iff_ne_zero.mpr hu
  have hae j : aeval z (err Z N j) = 0 := by
    rw [Ambient.zEval]
    rcases j with _ | (_ | i)
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_sub, map_mul, map_mul, eval_X, eval_X, eval_rename, eval_rename, ha,
        sub_self, Int.cast_zero]
  have hb : 3 * (P : ℝ) / 4 < P := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have : 0 < (P : ℝ) := by positivity
    linarith only [this]
  have wz : waeval z Zfactor = ↑(e Z ^ denominatorExponent I T : ℤ) := by
    rw [map_pow, waeval_basePoly, Ambient.zEval, eval_rename, map_intCast, Int.cast_pow]
  have wr : waeval z (Zb ^ s * factor) = ↑(clearingFactor I m T (e Z) (a iw) * e J ^ T : ℤ) := by
    have wx : waeval (R := k) z (X (iw, 0)) = ↑(a iw) := by
      rw [waeval_X]
      exact map_intCast (W.base (p := p) («s» := s)) _
    unfold z at wx ⊢
    simp only [map_mul, map_pow, waeval_basePoly, wx, Ambient.zEval, eval_rename, map_intCast,
      clearingFactor, Int.cast_mul, Int.cast_pow, mul_assoc, e]
  have main := (hj z haz hae).mono hb.le
  rw [pow_mul, ← mul_assoc, ← mul_pow] at main
  exact (((jet_value wz hb).mul_right _).symm.trans main).trans ((jet_value wr hb).mul_right _)

/-- Given the representative on one chart, for any low-weight invariant
derivative of F we can still represent its Jacobian twist jets (up to
predictable scalar factors on both sides) at low degree. -/
theorem ambient {σ : Type} (δ1 : δ ≤ 1) (hz : Deg 1 n Z)
    (hn : ∀ i, Deg 1 n (N i)) (hf : ChartRep Z N δ D F)
    {α : I × Fin s →₀ ℕ} (hα : Finsupp.weight (wt p) α ≤ (P : ℝ) / 4)
    (x y : I → σ) (w : σ) :
    ∃ g : WP σ s k,
      (∀ h : σ → ℝ, 0 ≤ h → (∀ i, h (x i) ≤ 1) → (∀ i, h (y i) ≤ 1) → h w ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (y i)) (h w) * P) g) ∧
      ∀ a : σ → ℤ,
        let e := eval (a ∘ x)
        (e Z : k) ≠ 0 →
        (∀ i, e (N i) * a w = e Z * a (y i)) →
        Jet (fun j => (a j : W p s k)) ((P : ℝ) / 2)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a w) * e J ^ T : ℤ) *
            rename (Prod.map x id) (invDeriv p α F)) := by
  obtain ⟨g, hg, hj⟩ := on_chart δ1 hz hn hf
  let r : τ → σ := Sum.elim x (fun i => i.elim w y)
  let β := α.mapDomain (Prod.map ix id)
  refine ⟨rename (Prod.map r id) (invDeriv p β g), ?_, ?_⟩
  · intro h h0 hx hy hw
    have h0' : 0 ≤ h ∘ r := fun _ => h0 _
    have h1 : h ∘ r ≤ 1 := by
      rintro (i | (_ | i))
      · exact hx i
      · exact hw
      · exact hy i
    exact (((hg _ h0' h1).invDeriv_scaled β).mono
      (sub_le_self _ (weight_nonneg (scaledWt_nonneg p h0') β))).rename fun _ => le_rfl
  · intro a e hu ha
    have hβ : Finsupp.weight (wt p) β ≤ (P : ℝ) / 4 := by
      rw [weight_mapDomain]
      exact hα
    have hb : (P : ℝ) / 2 ≤ 3 * P / 4 - Finsupp.weight (wt p) β := by linarith only [hβ]
    have lin (n : ℤ) (f : WP τ s k) : invDeriv p β ((n : WP τ s k) * f) = ↑n * invDeriv p β f := by
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hi := ((hj (a ∘ r) hu ha).invDeriv β).mono hb
    rw [lin, lin, invDeriv_rename p Sum.inl_injective] at hi
    have h := jet_rename r (z := fun j => (a j : W p s k)) hi
    rw [map_mul, map_mul, map_intCast, map_intCast, rename_rename] at h
    exact h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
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
@[reducible] noncomputable def ec76064_3062_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76064_3062_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_3062_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_3062_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_3062_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_3062_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) ec76064_3062_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) ec76064_3062_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_3062_1_105 ec76064_3062_1_488

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_563 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec76064_3062_1_164 (ec76064_3062_1_515 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_3062_1_191 ec76064_3062_1_539

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_615 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_3062_1_147 (ec76064_3062_1_554 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_627 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ ec76064_3062_1_199 (ec76064_3062_1_567 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_3062_1_148 ec76064_3062_1_572

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_3062_1_199 ec76064_3062_1_569

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_669 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_3062_1_84 (ec76064_3062_1_592 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_802 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_164 (ec76064_3062_1_792 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_867 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_164 (ec76064_3062_1_859 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_921 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_950 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1317 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_802 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_4235_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_124

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_181

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_173

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_174

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_256 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_22) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_22 (ec76064_4235_1_150 K) ec76064_4235_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_4235_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76064_4235_1_23 ec76064_4235_1_149 ec76064_4235_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_266 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_16) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_16 (ec76064_4235_1_185 K) (ec76064_4235_1_94 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_53 ec76064_4235_1_177 ec76064_4235_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_345 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_0) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_0 (ec76064_4235_1_277 K) (ec76064_4235_1_157 L H)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_347 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_56) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_56 (ec76064_4235_1_165 K) (ec76064_4235_1_266 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_367 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_51) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_51 (ec76064_4235_1_69 L) (ec76064_4235_1_345 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_370 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_84) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_84 (ec76064_4235_1_3 B) (ec76064_4235_1_347 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_376 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_79) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_79 (ec76064_4235_1_171 B) ec76064_4235_1_323

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_378 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_49) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_49 (ec76064_4235_1_264 K) (ec76064_4235_1_256 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_396 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_77) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_77 (ec76064_4235_1_14 H) (ec76064_4235_1_367 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_399 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_89) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_89 ec76064_4235_1_39 (ec76064_4235_1_378 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_416 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_102) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_102 (ec76064_4235_1_150 K) (ec76064_4235_1_370 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_417 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_96) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_96 ec76064_4235_1_36 (ec76064_4235_1_399 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_418 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_105) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_105 (ec76064_4235_1_148 B) (ec76064_4235_1_376 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_426 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_100) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_100 (ec76064_4235_1_265 K) (ec76064_4235_1_396 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_115) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_115 ec76064_4235_1_180 (ec76064_4235_1_417 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_428 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_116) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_116 (ec76064_4235_1_162 B) (ec76064_4235_1_418 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_432 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_127) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_127 (ec76064_4235_1_19 B) (ec76064_4235_1_428 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_433 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_126) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_126 ec76064_4235_1_35 (ec76064_4235_1_427 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_436 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_112) :=
  fun (L : Nat) (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_112 (ec76064_4235_1_319 L K) (ec76064_4235_1_416 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_440 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_110) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_110 (ec76064_4235_1_185 K) (ec76064_4235_1_426 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_445 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_132) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_132 (ec76064_4235_1_74 K) (ec76064_4235_1_433 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_447 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_124) :=
  fun (L : Nat) (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_124 (ec76064_4235_1_69 L) (ec76064_4235_1_436 L B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_450 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_134) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_134 ec76064_4235_1_172 (ec76064_4235_1_432 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_451 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_143) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_143 (ec76064_4235_1_11 K) (ec76064_4235_1_445 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_453 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_125) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_125 (ec76064_4235_1_165 K) (ec76064_4235_1_440 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_454 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_138) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_138 (ec76064_4235_1_8 K) (ec76064_4235_1_450 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_459 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_135) :=
  fun (L : Nat) (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_135 (ec76064_4235_1_265 K) (ec76064_4235_1_447 L B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_460 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_133) :=
  fun (L : Nat) (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_133 (ec76064_4235_1_166 K) (ec76064_4235_1_453 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_461 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_159) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_159 ec76064_4235_1_38 (ec76064_4235_1_454 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_463 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_156) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_156 (ec76064_4235_1_189 K) (ec76064_4235_1_451 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_466 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_142) :=
  fun (L : Nat) (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec76064_4235_1_142 (ec76064_4235_1_74 K) (ec76064_4235_1_459 L B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_467 :
    Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_139) :=
  fun (L : Nat) (B H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_139 (ec76064_4235_1_3 B) (ec76064_4235_1_460 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_468 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) ec76064_4235_1_174) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) ec76064_4235_1_174 ec76064_4235_1_31 (ec76064_4235_1_461 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_474 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_480 :
    Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_160) :=
  fun (L : Nat) (B H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_160 (ec76064_4235_1_11 K) (ec76064_4235_1_467 L B H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_481 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_173) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_173 (ec76064_4235_1_168 K) (ec76064_4235_1_463 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_482 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_495 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) ec76064_4235_1_187) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) ec76064_4235_1_187 ec76064_4235_1_175 (ec76064_4235_1_481 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_498 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_508 :
    Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_181) :=
  fun (L : Nat) (B H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec76064_4235_1_181 (ec76064_4235_1_335 L H K) (ec76064_4235_1_480 L B H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_512 :
    Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_668 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec76064_4235_1_125) :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_453 L H K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_674 :
    Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_512 L B H K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_695 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_84) :=
  fun (B K : Real) ↦ ec76064_4235_1_370 B K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_696 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_102) :=
  fun (B K : Real) ↦ ec76064_4235_1_416 B K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_700 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec76064_4235_1_112) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_436 L B K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_702 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_474 L B K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec70422_944_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_9

@[reducible] noncomputable def ec70422_944_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_944_1_10

@[reducible] noncomputable def ec70422_944_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70422_944_1_8

@[reducible] noncomputable def ec70422_944_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_4

@[reducible] noncomputable def ec70422_944_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_3

@[reducible] noncomputable def ec70422_944_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_17

@[reducible] noncomputable def ec70422_944_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_19

@[reducible] noncomputable def ec70422_944_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_14

@[reducible] noncomputable def ec70422_944_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_31

@[reducible] noncomputable def ec70422_944_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_32

@[reducible] noncomputable def ec70422_944_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) (nat_lit 1)) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4416032145408))

@[reducible] noncomputable def ec70422_944_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040))

@[reducible] noncomputable def ec70422_944_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_29

@[reducible] noncomputable def ec70422_944_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec70422_944_1_22 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec70422_944_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_41

@[reducible] noncomputable def ec70422_944_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec70422_944_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec70422_944_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_58

@[reducible] noncomputable def ec70422_944_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_68

@[reducible] noncomputable def ec70422_944_1_93 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_4) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70422_944_1_4 (ec70422_944_1_7 x) (ec70422_944_1_56 x)

@[reducible] noncomputable def ec70422_944_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_9) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec70422_944_1_9 ec70422_944_1_23 (ec70422_944_1_49 x)

@[reducible] noncomputable def ec70422_944_1_99 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_3) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_3 ec70422_944_1_23 (ec70422_944_1_43 x)

@[reducible] noncomputable def ec70422_944_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_19) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_19 x (ec70422_944_1_99 x)

@[reducible] noncomputable def ec70422_944_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_14) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec70422_944_1_14 ec70422_944_1_38 (ec70422_944_1_97 x)

@[reducible] noncomputable def ec70422_944_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_944_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70422_944_1_10 ec70422_944_1_89 ec70422_944_1_63

@[reducible] noncomputable def ec70422_944_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70422_944_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec70422_944_1_8 ec70422_944_1_105 ec70422_944_1_60

@[reducible] noncomputable def ec70422_944_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_31) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_31 (ec70422_944_1_18 x) (ec70422_944_1_119 x)

@[reducible] noncomputable def ec70422_944_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129

@[reducible] noncomputable def ec70422_944_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131

@[reducible] noncomputable def ec70422_944_1_147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_17) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70422_944_1_17 (ec70422_944_1_106 x) (ec70422_944_1_93 x)

@[reducible] noncomputable def ec70422_944_1_156 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_41) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_41 (Real.exp x) (ec70422_944_1_136 x)

@[reducible] noncomputable def ec70422_944_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec70422_944_1_32) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec70422_944_1_32 ec70422_944_1_105 (ec70422_944_1_128 x)

@[reducible] noncomputable def ec70422_944_1_163 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_944_1_29) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70422_944_1_29 (ec70422_944_1_86 x) (ec70422_944_1_147 x)

@[reducible] noncomputable def ec70422_944_1_170 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)

@[reducible] noncomputable def ec70422_944_1_179 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)

@[reducible] noncomputable def ec70422_944_1_184 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_58) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_58 (ec70422_944_1_96 x) (ec70422_944_1_156 x)

@[reducible] noncomputable def ec70422_944_1_185 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) ec70422_944_1_68) :=
  fun (x : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) ec70422_944_1_68 (ec70422_944_1_1 x) (ec70422_944_1_184 x)

@[reducible] noncomputable def ec70422_944_1_194 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_2 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1120_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70422_1120_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70422_1120_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70422_1120_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1120_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1120_1_1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec70422_1120_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70422_1120_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1120_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1120_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_43 :
    Nat :=
  ec70422_1120_1_37 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_44 :
    Nat :=
  ec70422_1120_1_32 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_46 :
    Nat :=
  ec70422_1120_1_33 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_48 :
    Nat :=
  ec70422_1120_1_34 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_69 :
    Nat :=
  ec70422_1120_1_32 ec70422_1120_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_71 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_72 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1120_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_75 :
    Nat :=
  ec70422_1120_1_34 ec70422_1120_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  ec70422_1120_1_2 ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_88 :
    Nat :=
  Nat.mul (nat_lit 4) ec70422_1120_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_76

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) (nat_lit 1) ec70422_1120_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70864))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_95 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70422_1120_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1120_1_2 (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_116 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_117 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec70422_1120_1_102 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_121 :
    Nat :=
  Nat.add ec70422_1120_1_46 ec70422_1120_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_122 :
    Nat :=
  Nat.add ec70422_1120_1_72 ec70422_1120_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_146 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_9) :=
  fun (n : Real) ↦ ec70422_1120_1_20 ec70422_1120_1_38 (ec70422_1120_1_115 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec70422_1120_1_0) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec70422_1120_1_0 (ec70422_1120_1_102 n) ec70422_1120_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_148 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70422_1120_1_4) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70422_1120_1_4 ec70422_1120_1_38 (ec70422_1120_1_116 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_149 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1120_1_1) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70422_1120_1_1 ec70422_1120_1_60 (ec70422_1120_1_117 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_145

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_151 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1120_1_6) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70422_1120_1_6 ec70422_1120_1_60 (ec70422_1120_1_119 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_9) :=
  ec70422_1120_1_20 ec70422_1120_1_123 ec70422_1120_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_159 :
    Nat :=
  ec70422_1120_1_154 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_160 :
    Nat :=
  ec70422_1120_1_155 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_162 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1120_1_29 (ec70422_1120_1_147 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_166 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_168 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70422_1120_1_19) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec70422_1120_1_19 n (ec70422_1120_1_148 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_10 ec70422_1120_1_132 ec70422_1120_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1120_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_171 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_172 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_173 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_175 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1120_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_176 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1120_1_171

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_177 :
    Nat :=
  ec70422_1120_1_5 ec70422_1120_1_170

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_179 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_180 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_45

omit [Fintype I] in
theorem ec70422_1120_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 ec70422_1120_1_23 ec70422_1120_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157

omit [Fintype I] in
theorem ec70422_1120_1_183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157

omit [Fintype I] in
theorem ec70422_1120_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_187 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1120_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_188 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_76

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_189 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_76

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_190 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1120_1_23) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_60 (ec70422_1120_1_146 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_193 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_194 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_198 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1120_1_39 (ec70422_1120_1_168 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_201 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_202 :
    Nat :=
  Nat.mul (nat_lit 3) ec70422_1120_1_194

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_204 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_206 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_207 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_208 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_211 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_213 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_214 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1120_1_49 (ec70422_1120_1_190 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_220 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_222 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_225 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_229 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_230 :
    Nat :=
  ec70422_1120_1_154 ec70422_1120_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_231 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec70422_1120_1_223 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_232 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_145

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_233 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1120_1_25) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70422_1120_1_25 (ec70422_1120_1_139 n) (ec70422_1120_1_149 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1120_1_24) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70422_1120_1_24 (ec70422_1120_1_139 n) (ec70422_1120_1_151 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_236 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_22) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_22 (ec70422_1120_1_125 n) ec70422_1120_1_169

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_239 :
    Nat :=
  ec70422_1120_1_155 ec70422_1120_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_241 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1120_1_239

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_245 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1120_1_40 (ec70422_1120_1_234 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_249 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1120_1_42 (ec70422_1120_1_233 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_254 :
    Nat :=
  Nat.add ec70422_1120_1_159 ec70422_1120_1_171

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_255 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_45) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_45 (ec70422_1120_1_12 n) (ec70422_1120_1_236 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_256 :
    Nat :=
  ec70422_1120_1_5 ec70422_1120_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_257 :
    Nat :=
  Nat.add ec70422_1120_1_187 ec70422_1120_1_173

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_258 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_259 :
    Nat :=
  Nat.add ec70422_1120_1_172 ec70422_1120_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_261 :
    Nat :=
  Nat.add ec70422_1120_1_189 ec70422_1120_1_202

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_263 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_259

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_264 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_261

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_265 :
    Nat :=
  Nat.add ec70422_1120_1_220 ec70422_1120_1_176

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_266 :
    Nat :=
  Nat.add ec70422_1120_1_213 ec70422_1120_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_267 :
    Nat :=
  Nat.add ec70422_1120_1_222 ec70422_1120_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_269 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_266

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_270 :
    Nat :=
  Nat.add ec70422_1120_1_166 ec70422_1120_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_271 :
    Nat :=
  Nat.add ec70422_1120_1_206 ec70422_1120_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_272 :
    Nat :=
  ec70422_1120_1_13 ec70422_1120_1_267

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_273 :
    Nat :=
  ec70422_1120_1_13 ec70422_1120_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_274 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_271

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_275 :
    Nat :=
  Nat.add ec70422_1120_1_225 ec70422_1120_1_201

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_276 :
    Nat :=
  Nat.add ec70422_1120_1_175 ec70422_1120_1_241

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_277 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1120_1_8) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec70422_1120_1_8 (ec70422_1120_1_182 n) (ec70422_1120_1_231 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_278 :
    Nat :=
  ec70422_1120_1_3 ec70422_1120_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_279 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec70422_1120_1_276

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_281 :
    Nat :=
  Nat.add ec70422_1120_1_211 ec70422_1120_1_229

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_282 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)

omit [Fintype I] in
theorem ec70422_1120_1_283 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) ec70422_1120_1_18 (ec70422_1120_1_277 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)

omit [Fintype I] in
theorem ec70422_1120_1_284 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1120_1_18 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)

omit [Fintype I] in
theorem ec70422_1120_1_285 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1120_1_18 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n)

omit [Fintype I] in
theorem ec70422_1120_1_287 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 ec70422_1120_1_9 ec70422_1120_1_87 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1120_1_23 ec70422_1120_1_157 ec70422_1120_1_9 ec70422_1120_1_123 ec70422_1120_1_87 ec70422_1120_1_181

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_291 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_76) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_76 (ec70422_1120_1_191 n) (ec70422_1120_1_255 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_293 :
    Nat :=
  Nat.add ec70422_1120_1_193 ec70422_1120_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_294 :
    Nat :=
  Nat.add ec70422_1120_1_272 ec70422_1120_1_177

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_295 :
    Nat :=
  ec70422_1120_1_13 ec70422_1120_1_293

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_297 :
    Nat :=
  Nat.add ec70422_1120_1_256 ec70422_1120_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_298 :
    Nat :=
  Nat.add ec70422_1120_1_208 ec70422_1120_1_281

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_299 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_300 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_89) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_89 (ec70422_1120_1_143 n) (ec70422_1120_1_291 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_305 :
    Nat :=
  Nat.add ec70422_1120_1_264 ec70422_1120_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_308 :
    Nat :=
  Nat.add ec70422_1120_1_274 ec70422_1120_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_309 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_98) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_98 ec70422_1120_1_131 (ec70422_1120_1_300 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_311 :
    Nat :=
  Nat.add ec70422_1120_1_273 ec70422_1120_1_279

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_314 :
    Nat :=
  Nat.add ec70422_1120_1_263 ec70422_1120_1_295

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_315 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_111) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_111 (ec70422_1120_1_221 n) (ec70422_1120_1_309 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_318 :
    Nat :=
  Nat.add ec70422_1120_1_294 ec70422_1120_1_297

omit [Fintype I] in
theorem ec70422_1120_1_320 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) ec70422_1120_1_8 (ec70422_1120_1_231 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) ec70422_1120_1_8 (ec70422_1120_1_182 n) (ec70422_1120_1_231 n) (ec70422_1120_1_283 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_321 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_114) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_114 (ec70422_1120_1_227 n) (ec70422_1120_1_315 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_324 :
    Nat :=
  Nat.add ec70422_1120_1_308 ec70422_1120_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_325 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_120) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_120 (ec70422_1120_1_192 n) (ec70422_1120_1_321 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_326 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_128) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_128 (ec70422_1120_1_110 n) (ec70422_1120_1_325 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_327 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_135) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_135 (ec70422_1120_1_97 n) (ec70422_1120_1_326 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_328 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_141) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_141 ec70422_1120_1_17 (ec70422_1120_1_327 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_330 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_144) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_144 ec70422_1120_1_15 (ec70422_1120_1_328 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_331 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_145) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_145 ec70422_1120_1_16 (ec70422_1120_1_330 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_333 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70864) ec70422_1120_1_150) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70864) ec70422_1120_1_150 ec70422_1120_1_14 (ec70422_1120_1_331 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_337 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n)

omit [Fintype I] in
theorem ec70422_1120_1_340 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1120_1_337 n)

omit [Fintype I] in
theorem ec70422_1120_1_346 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_337 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_348 :
    Nat :=
  Nat.add ec70422_1120_1_318 ec70422_1120_1_324

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_JetRepresentatives
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma poly (δ1 : δ ≤ 1)
    (hz : Deg 1 n C.Z) (hn : ∀ a i, Deg 1 n (C.N a i))
    {h : σ → ℝ} (ha : C.DegreeBounds n δ K h)
    (hpoly : HasChartPoly C.Z C.N δ C.m (C.T * P) p)
    (S : Finset (σ → ℤ)) (hs : ∀ z ∈ S, ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : k) ≠ 0) :
    ∃ F : WP I s k, SeedPolynomial K Index.x h .b .d S F := by
  obtain ⟨h0, hx, hy, hw, bf, bt, ba⟩ := ha
  obtain ⟨F, hne, hf, charts⟩ := hpoly
  refine ⟨F, hne, hf.mono ?_, fun α hα => ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right bf (Nat.cast_nonneg _)
  choose g deg jet using fun a =>
    ambient δ1 hz (hn a) (charts a) hα (Index.x (A := A)) (Index.y a) Index.w
  have budget (v : σ → ℝ) (hv : 0 ≤ v) (vx : ∀ i, v (.x i) ≤ 1) (vw : v .w ≤ 1)
      (a : A) (vy : ∀ i, v (.y a i) ≤ 1) (j : σ) (e : ℝ)
      (he : v j + weightedDegreeCost I n δ C.m C.T (∑ i, v (.y a i)) (v .w) ≤ e) :
      Deg (scaledWt p v) (e * P) (X (j, 0) ^ P * g a) := by
    have hx' : Deg (scaledWt p v) (v j) (X (j, 0) : R) := Deg.X (by simp [scaledWt, wt])
    refine ((hx'.pow P).mul (deg _ v hv vx vy vw)).mono ?_
    rw [mul_comm (P : ℝ), ← add_mul]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  have total j a : Deg (wt p) (K * P) (X (j, 0) ^ P * g a) := by
    rw [← scaledWt_one]
    refine budget 1 zero_le_one (fun _ => le_rfl) le_rfl _ (fun _ => le_rfl) _ _ ?_
    simpa using bt
  refine ⟨_, ∑ a, X (Index.t a, 0) ^ P * g a, total .r C.star, Deg.sum (fun _ _ => total _ _),
    budget h h0 hx hw _ hy _ _ ba, fun z hzs => ?_⟩
  obtain ⟨u, valid, rfl, hu⟩ := hs z hzs
  exact represent u rfl (fun a => jet a (C.label u) hu (valid.2 a))

end

/-- Jet condition for `SeedData`: on any finite collection of labels,
a suitable polynomial exists for arbitrarily large primes. -/
theorem seed_jets (δ1 : δ ≤ 1)
    (hz : C.Z.totalDegree ≤ n) (hn : ∀ a i, (C.N a i).totalDegree ≤ n)
    {h : σ → ℝ} (ha : C.DegreeBounds n δ K h)
    (cert : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly C.Z C.N δ C.m (C.T * p ^ C.m) p)
    (S : Finset (σ → ℤ)) (hs : ∀ z ∈ S, C.Labeled z) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F : WP I s (ZMod p)),
      SeedPolynomial K Index.x h .b .d S F := by
  have good : ∀ᶠ p : ℕ in atTop, ∀ z ∈ S,
      ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : ZMod p) ≠ 0 := by
    refine (eventually_all_finset S).mpr fun z hz' => ?_
    obtain ⟨u, hu, hzu⟩ := hs z hz'
    exact (Ambient.red_ne hu.1).mono fun _ hp => ⟨u, hu, hzu, hp⟩
  have primes : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (primes.and_eventually (cert.and good)).mono
  rintro p ⟨hp, hc, hv⟩
  have inst : Fact p.Prime := ⟨hp⟩
  exact ⟨inst, poly δ1 ((Deg.total _).mono hz) (fun a i => (Deg.total _).mono (hn a i)) ha
    hc S hv⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec70991_6921_1_3190 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1616 ec70991_6921_1_1563) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3189 r n I ec_h0 A C (ec70991_6921_1_655 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3208 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1995) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1995 Bool.false (nat_lit 255) (ec70991_6921_1_3190 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3310 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1684 ec70991_6921_1_1607) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3309 r n I ec_h0 A C (ec70991_6921_1_655 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3317 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1461 ec70991_6921_1_1605) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3300 r n I ec_h0 A C (ec70991_6921_1_2483 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3330 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2038) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2038 Bool.false (nat_lit 127) (ec70991_6921_1_3310 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3333 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_6921_1_1953) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1953 Bool.false (nat_lit 767) (ec70991_6921_1_3317 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3348 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2045 ec70991_6921_1_2204) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2045 ec70991_6921_1_2204 Bool.false Bool.false (ec70991_6921_1_3330 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3349 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1960 ec70991_6921_1_2111) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1960 ec70991_6921_1_2111 Bool.false Bool.false (ec70991_6921_1_3333 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3397 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1503 ec70991_6921_1_1678) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3392 r n I ec_h0 A C (ec70991_6921_1_2483 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3406 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 383)) ec70991_6921_1_1988) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1988 Bool.false (nat_lit 383) (ec70991_6921_1_3397 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3409 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1468 ec70991_6921_1_1581) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3402 r n I ec_h0 A C (ec70991_6921_1_2483 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3413 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1999 ec70991_6921_1_2143) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_1999 ec70991_6921_1_2143 Bool.false Bool.false (ec70991_6921_1_3406 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3416 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_1949) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1949 Bool.false (nat_lit 2815) (ec70991_6921_1_3409 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3422 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1962 ec70991_6921_1_2129) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1962 ec70991_6921_1_2129 Bool.false Bool.false (ec70991_6921_1_3416 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3437 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1428 ec70991_6921_1_1462) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3426 r n I ec_h0 A C (ec70991_6921_1_2481 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3441 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1975 ec70991_6921_1_1541) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3429 r n I ec_h0 A C (ec70991_6921_1_2500 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3445 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_6921_1_1878) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1878 Bool.false (nat_lit 767) (ec70991_6921_1_3437 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3449 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2106) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2106 Bool.false (nat_lit 255) (ec70991_6921_1_3441 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3461 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1890 ec70991_6921_1_2265) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1890 ec70991_6921_1_2265 Bool.false Bool.false (ec70991_6921_1_3445 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3512 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1486 ec70991_6921_1_1513) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3504 r n I ec_h0 A C (ec70991_6921_1_2481 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3527 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1926) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1926 Bool.false (nat_lit 255) (ec70991_6921_1_3512 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3537 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2020 ec70991_6921_1_1590) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3528 r n I ec_h0 A C (ec70991_6921_1_2500 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3540 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1935 ec70991_6921_1_2293) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_1935 ec70991_6921_1_2293 Bool.false Bool.false (ec70991_6921_1_3527 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3545 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2139) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2139 Bool.false (nat_lit 127) (ec70991_6921_1_3537 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3561 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1380 ec70991_6921_1_1513) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3549 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec70991_6921_1_156 I ec_h0) n (ec70991_6921_1_307 r n I ec_h0 A ec_h1 C h) (ec70991_6921_1_95 I ec_h0).1 (ec70991_6921_1_139 n (ec70991_6921_1_815 n (ec70991_6921_1_856 (ec70991_6921_1_308 ec70991_6921_1_890 (ec70991_6921_1_476 ec70991_6921_1_1307) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_91 (nat_lit 0) ec70991_6921_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_6921_1_1069) (ec70991_6921_1_1062 ec70991_6921_1_10 ec70991_6921_1_91 ec70991_6921_1_337 ec70991_6921_1_1789) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70991_6921_1_1086 ec70991_6921_1_416 ec70991_6921_1_1307 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_6921_1_1069 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_98 (nat_lit 0) ec70991_6921_1_334 ec70991_6921_1_1088 (ec70991_6921_1_1071 (nat_lit 1) ec70991_6921_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70991_6921_1_2004) ec70991_6921_1_1968) (ec70991_6921_1_1086 ec70991_6921_1_582 ec70991_6921_1_1040 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1069 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_97 (nat_lit 0) ec70991_6921_1_506 ec70991_6921_1_1088 (ec70991_6921_1_1071 ec70991_6921_1_153 ec70991_6921_1_97 ec70991_6921_1_647 ec70991_6921_1_1059) (ec70991_6921_1_159 (ec70991_6921_1_213 ec70991_6921_1_986 (Nat.add ec70991_6921_1_473 ec70991_6921_1_703) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_97 (nat_lit 0) ec70991_6921_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_6921_1_1118) (ec70991_6921_1_1116 ec70991_6921_1_51 ec70991_6921_1_97 ec70991_6921_1_817 ec70991_6921_1_1119) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1118 ec70991_6921_1_473 ec70991_6921_1_703 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_6921_1_1118 ec70991_6921_1_342 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_6921_1_1118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_699 (nat_lit 0) ec70991_6921_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_6921_1_1118) (ec70991_6921_1_1120 (nat_lit 1) ec70991_6921_1_699 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70991_6921_1_1865) ec70991_6921_1_1722)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1118 ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_338 ec70991_6921_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1118 ec70991_6921_1_699 ec70991_6921_1_212 (nat_lit 594) (ec70991_6921_1_1116 (nat_lit 1) ec70991_6921_1_699 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70991_6921_1_1865)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1118 ec70991_6921_1_97 ec70991_6921_1_351 (nat_lit 256) (ec70991_6921_1_1120 ec70991_6921_1_51 ec70991_6921_1_97 ec70991_6921_1_817 ec70991_6921_1_1119)) ec70991_6921_1_490))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_6921_1_1069 ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_797 ec70991_6921_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70991_6921_1_1069 ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_472 ec70991_6921_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1069 ec70991_6921_1_98 ec70991_6921_1_310 (nat_lit 1) (ec70991_6921_1_1062 (nat_lit 1) ec70991_6921_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70991_6921_1_2004)) (ec70991_6921_1_1062 ec70991_6921_1_153 ec70991_6921_1_97 ec70991_6921_1_647 ec70991_6921_1_1059)) (ec70991_6921_1_1071 ec70991_6921_1_10 ec70991_6921_1_91 ec70991_6921_1_337 ec70991_6921_1_1789) ec70991_6921_1_478)))) ec70991_6921_1_1281) (ec70991_6921_1_2481 r n I ec_h0 A ec_h1 C h))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3567 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_1894) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1894 Bool.false (nat_lit 127) (ec70991_6921_1_3561 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3602 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1960 ec70991_6921_1_2111) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3349 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3449 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3603 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1794 ec70991_6921_1_2008) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3541 r n I ec_h0 A C (ec70991_6921_1_3208 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3612 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1962 ec70991_6921_1_2129) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3422 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3498 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3613 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1999 ec70991_6921_1_2143) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3413 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3545 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3625 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1313 ec70991_6921_1_2176) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3272 r n I ec_h0 A C (ec70991_6921_1_3603 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3631 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2045 ec70991_6921_1_2204) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3348 r n I ec_h0 A C (ec70991_6921_1_3605 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3637 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2141 ec70991_6921_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3582 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3567 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3640 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1890 ec70991_6921_1_2265) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3461 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3602 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3651 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1935 ec70991_6921_1_2293) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3540 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3613 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3653 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2383 ec70991_6921_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2383 ec70991_6921_1_2432 Bool.false Bool.false (ec70991_6921_1_3651 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3668 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2162 ec70991_6921_1_2266) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3534 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3637 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3670 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2403 ec70991_6921_1_2409) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2403 ec70991_6921_1_2409 Bool.false Bool.false (ec70991_6921_1_3668 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3673 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2058 ec70991_6921_1_2229) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3599 r n I ec_h0 A C (ec70991_6921_1_3625 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3674 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2425 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2374 ec70991_6921_1_2425) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2374 ec70991_6921_1_2425 Bool.true Bool.false (ec70991_6921_1_3673 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3677 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2234 ec70991_6921_1_2371) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3619 r n I ec_h0 A C (ec70991_6921_1_3640 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3678 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2443 ec70991_6921_1_2520) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2443 ec70991_6921_1_2520 Bool.false Bool.false (ec70991_6921_1_3677 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3683 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2225 ec70991_6921_1_2363) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3654 r n I ec_h0 A C (ec70991_6921_1_3631 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3684 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2439 ec70991_6921_1_2455) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2439 ec70991_6921_1_2455 Bool.true Bool.false (ec70991_6921_1_3683 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3687 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2383 ec70991_6921_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3653 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3655 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3688 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2496 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2502 ec70991_6921_1_2496) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2502 ec70991_6921_1_2496 Bool.false Bool.false (ec70991_6921_1_3687 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3689 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2374 ec70991_6921_1_2425) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3674 r n I ec_h0 A C (ec70991_6921_1_3656 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3690 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2486 ec70991_6921_1_2570) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2486 ec70991_6921_1_2570 Bool.true Bool.false (ec70991_6921_1_3689 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3710 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2439 ec70991_6921_1_2455) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3684 r n I ec_h0 A C (ec70991_6921_1_3686 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3711 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2561 ec70991_6921_1_2576) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2561 ec70991_6921_1_2576 Bool.true Bool.false (ec70991_6921_1_3710 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3798 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_944 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec70991_6921_1_1887 r I ec_h0 A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C)) ↦ ec70991_6921_1_165 (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1887 r I ec_h0 A C) (ec70991_6921_1_2495 r n I ec_h0 A ec_h1 C h) h_1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3799 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_156 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C)) ↦ ec70991_6921_1_2226 I ec_h0 (ec70991_6921_1_1585 I ec_h0 (ec70991_6921_1_2146 I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_265 (ec70991_6921_1_3761 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec70991_6921_1_155 (ec70991_6921_1_3761 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (Nat.add ec70991_6921_1_886 ec70991_6921_1_1571) ec70991_6921_1_155 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_431 (ec70991_6921_1_357 ec70991_6921_1_143) (ec70991_6921_1_3787 I ec_h0) (ec70991_6921_1_3786 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3795 I ec_h0) (ec70991_6921_1_3772 I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70991_6921_1_3766 I ec_h0 ec70991_6921_1_886 ec70991_6921_1_1571 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_3794 I ec_h0) ec70991_6921_1_248 ec70991_6921_1_155 ec70991_6921_1_632 ec70991_6921_1_431 (ec70991_6921_1_3786 I ec_h0 ec70991_6921_1_217 ec70991_6921_1_248 (ec70991_6921_1_3789 I ec_h0) (ec70991_6921_1_3758 I ec_h0)) (ec70991_6921_1_3787 I ec_h0) ec70991_6921_1_1083) (ec70991_6921_1_3766 I ec_h0 ec70991_6921_1_836 ec70991_6921_1_1195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_3794 I ec_h0) ec70991_6921_1_233 (ec70991_6921_1_3769 I ec_h0) ec70991_6921_1_518 ec70991_6921_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_3794 I ec_h0) ec70991_6921_1_155 ec70991_6921_1_448 (nat_lit 2) (ec70991_6921_1_3786 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70991_6921_1_2400 I ec_h0))) (ec70991_6921_1_3771 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_3769 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_3790 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_6921_1_3769 I ec_h0) ec70991_6921_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_3769 I ec_h0) ec70991_6921_1_233) (ec70991_6921_1_936 I ec_h0) ec70991_6921_1_938 (ec70991_6921_1_3773 I ec_h0 ec70991_6921_1_155 (ec70991_6921_1_3791 I ec_h0)) (ec70991_6921_1_3596 r n I ec_h0 A C (ec70991_6921_1_3690 r n I ec_h0 A C (ec70991_6921_1_3678 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3646 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3452 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3536 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2091 Bool.false (nat_lit 255) (ec70991_6921_1_3490 r n I ec_h0 A C (ec70991_6921_1_3798 r n I ec_h0 A ec_h1 C h h_1)))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_3794 I ec_h0) (ec70991_6921_1_3769 I ec_h0) (ec70991_6921_1_3754 I ec_h0) ec70991_6921_1_504 ec70991_6921_1_962 (ec70991_6921_1_3786 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_3769 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_3790 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_3794 I ec_h0) ec70991_6921_1_248 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_627 ec70991_6921_1_580 (ec70991_6921_1_3771 I ec_h0 ec70991_6921_1_217 ec70991_6921_1_248 (ec70991_6921_1_3789 I ec_h0) (ec70991_6921_1_3758 I ec_h0)) (ec70991_6921_1_3771 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3795 I ec_h0) (ec70991_6921_1_3772 I ec_h0))) (ec70991_6921_1_3755 I ec_h0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_3763 I ec_h0)))) (ec70991_6921_1_2375 I ec_h0))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3800 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C) → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2561 ec70991_6921_1_2576) (ec70991_6921_1_3711 r n I ec_h0 A C (ec70991_6921_1_3688 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3670 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3797 r n I ec_h0 A C ec70991_6921_1_2123 ec70991_6921_1_2296 Bool.false Bool.false (ec70991_6921_1_3796 r n I ec_h0 A C ec70991_6921_1_2113 Bool.false (nat_lit 127) (ec70991_6921_1_3566 r n I ec_h0 A C (ec70991_6921_1_3798 r n I ec_h0 A ec_h1 C h h_1))) (ec70991_6921_1_3797 r n I ec_h0 A C ec70991_6921_1_2052 ec70991_6921_1_2130 Bool.false Bool.false (ec70991_6921_1_3796 r n I ec_h0 A C ec70991_6921_1_2046 Bool.false (nat_lit 127) (ec70991_6921_1_3611 r n I ec_h0 A C (ec70991_6921_1_1433 I ec_h0 (ec70991_6921_1_3799 r n I ec_h0 A ec_h1 C h h_1)))) (ec70991_6921_1_3796 r n I ec_h0 A C ec70991_6921_1_2119 Bool.false (nat_lit 127) (ec70991_6921_1_3553 r n I ec_h0 A C (ec70991_6921_1_3773 I ec_h0 (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3791 I ec_h0) (ec70991_6921_1_280 (ec70991_6921_1_1552 I ec_h0) (Nat.add ec70991_6921_1_988 ec70991_6921_1_794) (ec70991_6921_1_3769 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70991_6921_1_3761 I ec_h0)) ec70991_6921_1_345 ec70991_6921_1_523 (ec70991_6921_1_3776 I ec_h0 (nat_lit 1) (ec70991_6921_1_3769 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_3783 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_3760 I ec_h0) (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_385 (nat_lit 2) (ec70991_6921_1_3775 I ec_h0 ec70991_6921_1_21 (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_1005 I ec_h0) (ec70991_6921_1_2128 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_3760 I ec_h0) ec70991_6921_1_988 ec70991_6921_1_794 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_3760 I ec_h0) (ec70991_6921_1_3769 I ec_h0) (ec70991_6921_1_3754 I ec_h0) ec70991_6921_1_271 ec70991_6921_1_790 (ec70991_6921_1_3775 I ec_h0 (nat_lit 1) (ec70991_6921_1_3769 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_3783 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_3760 I ec_h0) ec70991_6921_1_248 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_547 ec70991_6921_1_411 (ec70991_6921_1_3776 I ec_h0 ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_3765 I ec_h0) (ec70991_6921_1_3756 I ec_h0)) (ec70991_6921_1_3757 I ec_h0)) (ec70991_6921_1_3755 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_3760 I ec_h0) ec70991_6921_1_248 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_524 ec70991_6921_1_411 (ec70991_6921_1_3775 I ec_h0 ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_3765 I ec_h0) (ec70991_6921_1_3756 I ec_h0)) (ec70991_6921_1_3757 I ec_h0) (ec70991_6921_1_280 (ec70991_6921_1_1233 I ec_h0) (Nat.add ec70991_6921_1_754 ec70991_6921_1_1000) ec70991_6921_1_248 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_547 ec70991_6921_1_385 (ec70991_6921_1_3778 I ec_h0 ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_3774 I ec_h0) (ec70991_6921_1_3762 I ec_h0)) (ec70991_6921_1_3782 I ec_h0 ec70991_6921_1_21 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_470 (ec70991_6921_1_3780 I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70991_6921_1_3788 I ec_h0 ec70991_6921_1_754 ec70991_6921_1_1000 Bool.false Bool.true (ec70991_6921_1_3770 I ec_h0 ec70991_6921_1_248 ec70991_6921_1_155 ec70991_6921_1_524 ec70991_6921_1_345 (ec70991_6921_1_3782 I ec_h0 ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_3774 I ec_h0) (ec70991_6921_1_3762 I ec_h0)) (ec70991_6921_1_3792 I ec_h0) ec70991_6921_1_1083) (ec70991_6921_1_3788 I ec_h0 ec70991_6921_1_755 ec70991_6921_1_450 Bool.false Bool.true (ec70991_6921_1_3770 I ec_h0 ec70991_6921_1_233 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_383 ec70991_6921_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_3768 I ec_h0) ec70991_6921_1_155 ec70991_6921_1_271 (nat_lit 2) (ec70991_6921_1_3782 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_2165 I ec_h0))) (ec70991_6921_1_3778 I ec_h0 ec70991_6921_1_21 (ec70991_6921_1_3761 I ec_h0) ec70991_6921_1_470 (ec70991_6921_1_3780 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70991_6921_1_233 (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_3761 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (Nat.add ec70991_6921_1_773 ec70991_6921_1_837) ec70991_6921_1_233 (ec70991_6921_1_3781 I ec_h0) (Nat.mul (nat_lit 2) ec70991_6921_1_302) (ec70991_6921_1_226 ec70991_6921_1_143) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_3779 I ec_h0) ec70991_6921_1_155 ec70991_6921_1_302 (nat_lit 2) (ec70991_6921_1_3784 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70991_6921_1_3767 I ec_h0))) (ec70991_6921_1_3785 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_3764 I ec_h0) (ec70991_6921_1_3793 I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_3779 I ec_h0) ec70991_6921_1_773 ec70991_6921_1_837 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_3779 I ec_h0) ec70991_6921_1_727 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_3779 I ec_h0) ec70991_6921_1_155 (ec70991_6921_1_3777 I ec_h0) ec70991_6921_1_326 ec70991_6921_1_458 (ec70991_6921_1_3785 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70991_6921_1_3767 I ec_h0)) (ec70991_6921_1_3784 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_3777 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_3759 I ec_h0)) ((ec70991_6921_1_95 I ec_h0).2 (ec70991_6921_1_3799 r n I ec_h0 A ec_h1 C h h_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_3779 I ec_h0) (ec70991_6921_1_236 I ec_h0) (ec70991_6921_1_3781 I ec_h0) ec70991_6921_1_509 ec70991_6921_1_497 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_3779 I ec_h0) (ec70991_6921_1_3777 I ec_h0) ec70991_6921_1_415 (nat_lit 2) (ec70991_6921_1_3785 I ec_h0 ec70991_6921_1_37 (ec70991_6921_1_3777 I ec_h0) ec70991_6921_1_457 (ec70991_6921_1_3759 I ec_h0))) (ec70991_6921_1_3784 I ec_h0 ec70991_6921_1_143 (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_3764 I ec_h0) (ec70991_6921_1_3793 I ec_h0)) (ec70991_6921_1_1335 I ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70991_6921_1_3761 I ec_h0) (ec70991_6921_1_3781 I ec_h0) (ec70991_6921_1_3763 I ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_3768 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_3768 I ec_h0)) (ec70991_6921_1_3792 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3801 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_1896 r I ec_h0 A C) (ec70991_6921_1_944 r I A C) → False) → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1896 r I ec_h0 A C) (ec70991_6921_1_3800 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3812 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_147 (ec70991_6921_1_2022 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2591 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3815 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2392 r I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3804 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3816 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_147 (ec70991_6921_1_2022 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3812 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3818 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_449 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3809 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3819 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3807 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3821 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_449 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3808 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3843 :
    ∀ (I A : Type) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) {b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i b → @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) b i :=
  fun (I A : Type) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @ec70991_6921_1_93 I A i

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3844 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_943 r I A C) a → @LE.le.{0} Real Real.instLE (ec70991_6921_1_943 r I A C) (ec70991_6921_1_934 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) a :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec70991_6921_1_1492 r I A C

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n r : ℝ} {u : LabelData I A}
local notation "s" => (C.m + 1 : ℕ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec23433_2402_1_19

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_27

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec23433_2402_1_6

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec23433_2402_1_27

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec23433_2402_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec23433_2402_1_26

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_77

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_62

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (r : Real) ↦ ec23433_2402_1_25 r (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_62

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_77

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_66

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_94 :
    Nat :=
  ec23433_2402_1_82 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_96 :
    Nat :=
  ec23433_2402_1_85 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_79

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec23433_2402_1_71

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec23433_2402_1_57

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_69

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_105 :
    Nat :=
  ec23433_2402_1_88 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec23433_2402_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_108 :
    Nat :=
  ec23433_2402_1_81 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_124 :
    Nat :=
  ec23433_2402_1_118 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_126 :
    Nat :=
  ec23433_2402_1_116 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_129 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_130 :
    Nat :=
  ec23433_2402_1_117 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_131 :
    Nat :=
  ec23433_2402_1_82 ec23433_2402_1_6

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_94

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_139 :
    ∀ («s» : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 «s» (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 «s» d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_141 :
    ∀ («s» : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 «s» (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 «s») (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_142 :
    ∀ («s» : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 «s» (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 «s») x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_143 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec23433_2402_1_95 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_144 :
    Nat :=
  ec23433_2402_1_122 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_145 :
    Nat :=
  ec23433_2402_1_88 ec23433_2402_1_26

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_98

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_148 :
    Nat :=
  ec23433_2402_1_110 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_150 :
    Nat :=
  Nat.mul (nat_lit 10) ec23433_2402_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_151 :
    ∀ («s» : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23433_2402_1_95), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 «s» ec23433_2402_1_95 «s» :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23433_2402_1_95

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68304))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_146

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_158 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_160 :
    Nat :=
  ec23433_2402_1_152 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_162 :
    Nat :=
  ec23433_2402_1_117 ec23433_2402_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_166 :
    Nat :=
  Nat.add ec23433_2402_1_148 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16528))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_169 :
    Nat :=
  ec23433_2402_1_118 ec23433_2402_1_19

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_171 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_124

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_172 :
    Nat :=
  ec23433_2402_1_110 ec23433_2402_1_27

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_173 :
    Nat :=
  ec23433_2402_1_122 ec23433_2402_1_27

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_175 :
    Nat :=
  ec23433_2402_1_111 ec23433_2402_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_179 :
    Nat :=
  ec23433_2402_1_154 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_180 :
    Nat :=
  Nat.mul (nat_lit 10) ec23433_2402_1_126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_181 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 917572))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_185 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec23433_2402_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_190 :
    Nat :=
  ec23433_2402_1_116 ec23433_2402_1_57

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_191 :
    Nat :=
  ec23433_2402_1_154 ec23433_2402_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_195 :
    Nat :=
  ec23433_2402_1_117 ec23433_2402_1_71

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_196 :
    Nat :=
  ec23433_2402_1_110 ec23433_2402_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_164

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_198 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_172

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_199 :
    Nat :=
  ec23433_2402_1_152 ec23433_2402_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_200 :
    Nat :=
  ec23433_2402_1_122 ec23433_2402_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_201 :
    Nat :=
  ec23433_2402_1_111 ec23433_2402_1_71

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_202 :
    Nat → Nat :=
  Nat.add ec23433_2402_1_198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_203 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec23433_2402_1_171

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_196

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_193

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_208 :
    Nat :=
  ec23433_2402_1_152 ec23433_2402_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_209 :
    Nat :=
  ec23433_2402_1_154 ec23433_2402_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_216 :
    Nat :=
  Nat.add ec23433_2402_1_96 ec23433_2402_1_131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_217 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_27) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_63 (ec23433_2402_1_87 ℓ) (ec23433_2402_1_84 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_218 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec23433_2402_1_6) :=
  fun (r : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec23433_2402_1_6 r ec23433_2402_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_221 :
    Nat :=
  Nat.mul (nat_lit 2) ec23433_2402_1_208

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_224 :
    Nat :=
  ec23433_2402_1_154 ec23433_2402_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_237 :
    Nat :=
  Nat.add ec23433_2402_1_150 ec23433_2402_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_239 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_16) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_16 (ec23433_2402_1_20 n) ec23433_2402_1_181

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_242

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_233

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_234

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_252 :
    Nat :=
  Nat.add ec23433_2402_1_173 ec23433_2402_1_144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_255 :
    Nat :=
  Nat.add ec23433_2402_1_180 ec23433_2402_1_169

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_263 :
    Nat :=
  Nat.add ec23433_2402_1_190 ec23433_2402_1_124

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_267 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_272 :
    ∀ (r : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) ec23433_2402_1_62 (ec23433_2402_1_218 r) :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_274 :
    Nat :=
  Nat.add ec23433_2402_1_201 ec23433_2402_1_175

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_277 :
    Nat :=
  Nat.add ec23433_2402_1_200 ec23433_2402_1_173

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_278 :
    Nat :=
  Nat.add ec23433_2402_1_162 ec23433_2402_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_279 :
    ∀ (r : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_267 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_267 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_282 :
    Nat :=
  Nat.add ec23433_2402_1_160 ec23433_2402_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_305 :
    Nat :=
  Nat.add ec23433_2402_1_221 ec23433_2402_1_179

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_352 :
    Nat :=
  Nat.add ec23433_2402_1_209 ec23433_2402_1_224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_359 :
    Nat :=
  Nat.add ec23433_2402_1_252 ec23433_2402_1_196

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_365 :
    Nat :=
  Nat.add ec23433_2402_1_130 ec23433_2402_1_274

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_366 :
    Nat :=
  Nat.add ec23433_2402_1_277 ec23433_2402_1_148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_391 :
    Nat :=
  Nat.add ec23433_2402_1_255 ec23433_2402_1_203

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_465 :
    Nat :=
  Nat.add ec23433_2402_1_158 ec23433_2402_1_359

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_479 :
    Nat :=
  Nat.add ec23433_2402_1_199 ec23433_2402_1_352

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_486 :
    Nat :=
  ec23433_2402_1_202 ec23433_2402_1_366

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_544 :
    ∀ (r : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) ec23433_2402_1_6 ec23433_2402_1_156 :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) ec23433_2402_1_6 r ec23433_2402_1_156 (ec23433_2402_1_272 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_562 :
    Nat :=
  Nat.add ec23433_2402_1_479 ec23433_2402_1_305

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec9403_3318_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) ec9403_3318_1_9

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_85 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) ec9403_3318_1_15

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_47

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec9403_3318_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_21

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec9403_3318_1_35

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_3318_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec9403_3318_1_6

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec9403_3318_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_5

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec9403_3318_1_52

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_113 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) ec9403_3318_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_84

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_84

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec9403_3318_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_136 :
    Nat :=
  ec9403_3318_1_127 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_137 :
    Nat :=
  ec9403_3318_1_118 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_3318_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_144 :
    Nat :=
  ec9403_3318_1_116 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_145 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec9403_3318_1_100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_94

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_151 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_91

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_154 :
    Nat :=
  ec9403_3318_1_130 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_155 :
    Nat :=
  ec9403_3318_1_120 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec9403_3318_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec9403_3318_1_92

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_106

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_166 :
    Nat :=
  ec9403_3318_1_119 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) ec9403_3318_1_89

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_132

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 s ec9403_3318_1_133 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_205 :
    Nat :=
  ec9403_3318_1_199 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_206 :
    Nat :=
  ec9403_3318_1_193 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_207 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9019404) ec9403_3318_1_156 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_169

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_209 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_210 :
    Nat :=
  ec9403_3318_1_185 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_211 :
    Nat :=
  ec9403_3318_1_120 ec9403_3318_1_52

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_212 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_213 :
    Nat :=
  ec9403_3318_1_191 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_215 :
    Nat :=
  ec9403_3318_1_190 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_216 :
    Nat :=
  ec9403_3318_1_179 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_220 :
    Nat :=
  ec9403_3318_1_129 ec9403_3318_1_6

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_222 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 s ec9403_3318_1_135 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_224 :
    Nat :=
  ec9403_3318_1_119 ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec9403_3318_1_34 ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19088))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_134

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_229 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_230 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_155

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_231 :
    Nat :=
  ec9403_3318_1_116 ec9403_3318_1_9

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_234 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_236 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_237 :
    Nat :=
  ec9403_3318_1_174 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_239 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_240 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_241 :
    Nat :=
  ec9403_3318_1_177 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148528))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_246 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec9403_3318_1_135 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_247 :
    Nat :=
  ec9403_3318_1_183 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_249 :
    Nat :=
  ec9403_3318_1_127 ec9403_3318_1_6

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_250 :
    Nat :=
  ec9403_3318_1_202 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_251 :
    Nat :=
  ec9403_3318_1_189 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_252 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) ec9403_3318_1_156), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 s ec9403_3318_1_156 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_253 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_135) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec9403_3318_1_135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_255 :
    Nat :=
  Nat.mul (nat_lit 2254849) ec9403_3318_1_137

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_256 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_257 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_3318_1_133) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec9403_3318_1_133 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec9403_3318_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_258 :
    Nat :=
  ec9403_3318_1_194 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_261 :
    Nat :=
  ec9403_3318_1_124 ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_262 :
    Nat :=
  ec9403_3318_1_198 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_264 :
    Nat :=
  ec9403_3318_1_203 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_265 :
    Nat :=
  ec9403_3318_1_173 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_267 :
    Nat :=
  ec9403_3318_1_171 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_268 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_3318_1_136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_269 :
    Nat :=
  Nat.mul (nat_lit 10) ec9403_3318_1_154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_271 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_214

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_218

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_263

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_275 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_218

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_276 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_263

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_277 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_214

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_283 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec9403_3318_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100) :=
  fun (n : Real) ↦ ec9403_3318_1_145 (ec9403_3318_1_63 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_227

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_286 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_227

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_287 :
    Nat :=
  ec9403_3318_1_193 ec9403_3318_1_15

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_288 :
    Nat :=
  ec9403_3318_1_273 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_289 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec9403_3318_1_262

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_290 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_3318_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_294 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_3318_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_208

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_296 :
    Nat :=
  ec9403_3318_1_271 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_298 :
    Nat :=
  ec9403_3318_1_272 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_299 :
    Nat :=
  ec9403_3318_1_171 ec9403_3318_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_254

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_303 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_3318_1_213

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5484))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_305 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_306 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_3318_1_216

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_307 :
    Nat :=
  ec9403_3318_1_198 ec9403_3318_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_308 :
    Nat :=
  ec9403_3318_1_185 ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_309 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_3318_1_237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_310 :
    Nat :=
  ec9403_3318_1_177 ec9403_3318_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_311 :
    Nat :=
  ec9403_3318_1_199 ec9403_3318_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_312 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_313 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_3318_1_251

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_314 :
    Nat :=
  Nat.mul (nat_lit 2125) ec9403_3318_1_215

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_315 :
    Nat :=
  Nat.mul (nat_lit 1127424) ec9403_3318_1_205

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_316 :
    Nat :=
  ec9403_3318_1_179 ec9403_3318_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_317 :
    Nat :=
  ec9403_3318_1_277 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_318 :
    Nat :=
  ec9403_3318_1_275 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9268))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_321 :
    Nat :=
  Nat.mul (nat_lit 2254848) ec9403_3318_1_205

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4398046511224))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10348))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_326 :
    Nat :=
  ec9403_3318_1_189 ec9403_3318_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_327 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_328 :
    Nat :=
  ec9403_3318_1_202 ec9403_3318_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_329 :
    Nat :=
  ec9403_3318_1_174 ec9403_3318_1_15

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_330 :
    Nat :=
  ec9403_3318_1_194 ec9403_3318_1_23

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  ec9403_3318_1_56 ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_332 :
    Nat :=
  ec9403_3318_1_276 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec9403_3318_1_34 ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019400) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019400))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_335 :
    Nat :=
  ec9403_3318_1_191 ec9403_3318_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27056))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_337 :
    Nat :=
  ec9403_3318_1_183 ec9403_3318_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_338 :
    Nat :=
  ec9403_3318_1_285 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_342 :
    Nat :=
  ec9403_3318_1_279 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_343 :
    Nat :=
  ec9403_3318_1_286 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_345 :
    Nat :=
  ec9403_3318_1_274 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_346 :
    Nat :=
  ec9403_3318_1_173 ec9403_3318_1_35

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_348 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2254847)) ec9403_3318_1_209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_349 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_350 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_313

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_353 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_327

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_354 :
    Nat :=
  ec9403_3318_1_17 ec9403_3318_1_230

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_361 :
    Nat :=
  ec9403_3318_1_277 ec9403_3318_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_362 :
    Nat :=
  Nat.mul (nat_lit 1275) ec9403_3318_1_288

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_295

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_364 :
    Nat :=
  ec9403_3318_1_275 ec9403_3318_1_47

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_365 :
    Nat :=
  Nat.mul (nat_lit 2254848) ec9403_3318_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_366 :
    Nat :=
  Nat.mul (nat_lit 12) ec9403_3318_1_329

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_367 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_3318_1_338

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_368 :
    Nat :=
  ec9403_3318_1_173 ec9403_3318_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_369 :
    Nat :=
  Nat.mul (nat_lit 2125) ec9403_3318_1_318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_370 :
    Nat :=
  ec9403_3318_1_203 ec9403_3318_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_371 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_3318_1_310

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_372 :
    Nat :=
  ec9403_3318_1_286 ec9403_3318_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_373 :
    Nat :=
  ec9403_3318_1_174 ec9403_3318_1_89

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_374 :
    Nat :=
  ec9403_3318_1_202 ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_375 :
    Nat :=
  ec9403_3318_1_193 ec9403_3318_1_89

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_376 :
    Nat :=
  ec9403_3318_1_198 ec9403_3318_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_301

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_323

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_380 :
    Nat :=
  ec9403_3318_1_271 ec9403_3318_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_381 :
    Nat :=
  ec9403_3318_1_183 ec9403_3318_1_92

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_382 :
    Nat :=
  Nat.mul (nat_lit 10) ec9403_3318_1_335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_383 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_296

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_384 :
    Nat :=
  ec9403_3318_1_190 ec9403_3318_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_385 :
    Nat :=
  ec9403_3318_1_191 ec9403_3318_1_92

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_386 :
    Nat :=
  ec9403_3318_1_177 ec9403_3318_1_100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_387 :
    Nat :=
  ec9403_3318_1_199 ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_388 :
    Nat :=
  ec9403_3318_1_171 ec9403_3318_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_390 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_3318_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_391 :
    Nat :=
  ec9403_3318_1_272 ec9403_3318_1_47

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_392 :
    Nat :=
  ec9403_3318_1_194 ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_393 :
    Nat :=
  Nat.mul (nat_lit 1275) ec9403_3318_1_342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_394 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_3318_1_287

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_395 :
    Nat :=
  ec9403_3318_1_185 ec9403_3318_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_396 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_3318_1_326

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_397 :
    Nat :=
  ec9403_3318_1_189 ec9403_3318_1_100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_398 :
    Nat :=
  ec9403_3318_1_276 ec9403_3318_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_399 :
    Nat :=
  ec9403_3318_1_179 ec9403_3318_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_400 :
    Nat :=
  ec9403_3318_1_273 ec9403_3318_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_401 :
    Nat :=
  ec9403_3318_1_279 ec9403_3318_1_60

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_402 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_403 :
    Nat :=
  ec9403_3318_1_285 ec9403_3318_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_404 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_405 :
    Nat :=
  ec9403_3318_1_66 ec9403_3318_1_305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_408 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_410 :
    Nat :=
  Nat.add ec9403_3318_1_401 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_412 :
    Nat :=
  ec9403_3318_1_273 ec9403_3318_1_106

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_413 :
    Nat :=
  ec9403_3318_1_272 ec9403_3318_1_91

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_414 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_3318_1_388

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_416 :
    Nat :=
  ec9403_3318_1_279 ec9403_3318_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_417 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_395

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_418 :
    Nat :=
  Nat.mul (nat_lit 65536) ec9403_3318_1_384

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_419 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_3318_1_386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_420 :
    Nat :=
  ec9403_3318_1_277 ec9403_3318_1_106

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_421 :
    Nat :=
  ec9403_3318_1_285 ec9403_3318_1_111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_422 :
    Nat :=
  Nat.mul (nat_lit 297) ec9403_3318_1_372

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_423 :
    Nat :=
  ec9403_3318_1_274 ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_424 :
    Nat :=
  ec9403_3318_1_275 ec9403_3318_1_91

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_425 :
    Nat :=
  ec9403_3318_1_271 ec9403_3318_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_426 :
    Nat :=
  Nat.mul (nat_lit 1) ec9403_3318_1_392

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_427 :
    Nat :=
  ec9403_3318_1_286 ec9403_3318_1_111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_428 :
    Nat :=
  ec9403_3318_1_276 ec9403_3318_1_81

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_430 :
    Nat :=
  Nat.mul (nat_lit 64) ec9403_3318_1_376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_433 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26)) ec9403_3318_1_383

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_434 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_417

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_436 :
    Nat :=
  Nat.mul (nat_lit 64) ec9403_3318_1_413

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_437 :
    Nat :=
  ec9403_3318_1_276 ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_439 :
    Nat :=
  ec9403_3318_1_273 ec9403_3318_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_441 :
    Nat :=
  Nat.mul (nat_lit 39) ec9403_3318_1_425

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_442 :
    Nat :=
  ec9403_3318_1_286 ec9403_3318_1_134

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_443 :
    Nat :=
  ec9403_3318_1_274 ec9403_3318_1_156

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_444 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_3318_1_420

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_446 :
    Nat :=
  ec9403_3318_1_277 ec9403_3318_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_448 :
    Nat :=
  ec9403_3318_1_271 ec9403_3318_1_141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_449 :
    Nat :=
  ec9403_3318_1_275 ec9403_3318_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_450 :
    Nat :=
  ec9403_3318_1_285 ec9403_3318_1_134

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_451 :
    Nat :=
  ec9403_3318_1_272 ec9403_3318_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_455 :
    Nat :=
  ec9403_3318_1_59 ec9403_3318_1_410

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_462 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_3318_1_448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_464 :
    Nat :=
  Nat.add ec9403_3318_1_255 ec9403_3318_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_466 :
    Nat :=
  Nat.add ec9403_3318_1_269 ec9403_3318_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_467 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_468 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_437

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_469 :
    Nat :=
  Nat.mul (nat_lit 1) ec9403_3318_1_442

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_471 :
    Nat :=
  Nat.add ec9403_3318_1_261 ec9403_3318_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_478 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_451

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_487 :
    Nat :=
  Nat.add ec9403_3318_1_290 ec9403_3318_1_268

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_490 :
    Nat :=
  Nat.add ec9403_3318_1_330 ec9403_3318_1_258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_491 :
    Nat :=
  Nat.add ec9403_3318_1_311 ec9403_3318_1_205

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_497 :
    Nat :=
  ec9403_3318_1_57 ec9403_3318_1_478

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_498 :
    Nat :=
  ec9403_3318_1_59 ec9403_3318_1_467

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_500 :
    Nat :=
  Nat.add ec9403_3318_1_370 ec9403_3318_1_264

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_502 :
    Nat :=
  Nat.add ec9403_3318_1_321 ec9403_3318_1_328

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_506 :
    Nat :=
  Nat.add ec9403_3318_1_307 ec9403_3318_1_289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_508 :
    Nat :=
  ec9403_3318_1_404 ec9403_3318_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_518 :
    Nat :=
  Nat.add ec9403_3318_1_265 ec9403_3318_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_523 :
    Nat :=
  Nat.add ec9403_3318_1_303 ec9403_3318_1_390

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_526 :
    Nat :=
  Nat.add ec9403_3318_1_309 ec9403_3318_1_394

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_532 :
    Nat :=
  Nat.add ec9403_3318_1_392 ec9403_3318_1_330

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_533 :
    Nat :=
  Nat.add ec9403_3318_1_426 ec9403_3318_1_258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_534 :
    Nat :=
  ec9403_3318_1_404 ec9403_3318_1_310

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_535 :
    Nat :=
  ec9403_3318_1_350 ec9403_3318_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_536 :
    Nat :=
  Nat.add ec9403_3318_1_326 ec9403_3318_1_386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_538 :
    Nat :=
  Nat.add ec9403_3318_1_299 ec9403_3318_1_399

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_540 :
    Nat :=
  Nat.add ec9403_3318_1_315 ec9403_3318_1_374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_543 :
    Nat → Nat :=
  Nat.add ec9403_3318_1_540

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_545 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_548 :
    Nat :=
  Nat.add ec9403_3318_1_414 ec9403_3318_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_549 :
    Nat :=
  Nat.add ec9403_3318_1_387 ec9403_3318_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_551 :
    Nat :=
  Nat.add ec9403_3318_1_382 ec9403_3318_1_381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_552 :
    Nat :=
  ec9403_3318_1_350 ec9403_3318_1_419

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_553 :
    Nat :=
  Nat.add ec9403_3318_1_314 ec9403_3318_1_430

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_555 :
    Nat :=
  Nat.add ec9403_3318_1_416 ec9403_3318_1_296

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_559 :
    Nat :=
  Nat.add ec9403_3318_1_366 ec9403_3318_1_375

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_561 :
    Nat :=
  Nat.add ec9403_3318_1_471 ec9403_3318_1_166

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11)) ec9403_3318_1_526

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_565 :
    Nat :=
  ec9403_3318_1_17 ec9403_3318_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_566 :
    Nat :=
  ec9403_3318_1_66 ec9403_3318_1_538

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_569 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_536

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_570 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_534

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_576 :
    Nat :=
  Nat.add ec9403_3318_1_396 ec9403_3318_1_419

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_578 :
    Nat :=
  Nat.add ec9403_3318_1_422 ec9403_3318_1_367

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_579 :
    Nat :=
  Nat.add ec9403_3318_1_365 ec9403_3318_1_428

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_586 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_587 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_588 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1247)) ec9403_3318_1_555

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_590 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec9403_3318_1_553

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_591 :
    Nat :=
  Nat.add ec9403_3318_1_469 ec9403_3318_1_343

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_592 :
    Nat :=
  Nat.add ec9403_3318_1_372 ec9403_3318_1_450

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_593 :
    Nat :=
  Nat.add ec9403_3318_1_362 ec9403_3318_1_444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_595 :
    Nat :=
  Nat.add ec9403_3318_1_369 ec9403_3318_1_436

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_611 :
    Nat :=
  Nat.add ec9403_3318_1_424 ec9403_3318_1_449

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_619 :
    Nat :=
  Nat.add ec9403_3318_1_393 ec9403_3318_1_462

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_622 :
    Nat :=
  Nat.add ec9403_3318_1_412 ec9403_3318_1_439

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_623 :
    Nat :=
  Nat.add ec9403_3318_1_443 ec9403_3318_1_423

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_625 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_592

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_631 :
    Nat :=
  Nat.add ec9403_3318_1_491 ec9403_3318_1_374

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_637 :
    Nat :=
  Nat.add ec9403_3318_1_532 ec9403_3318_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_639 :
    Nat :=
  Nat.add ec9403_3318_1_490 ec9403_3318_1_395

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_640 :
    Nat :=
  Nat.add ec9403_3318_1_346 ec9403_3318_1_500

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_648 :
    Nat :=
  Nat.add ec9403_3318_1_533 ec9403_3318_1_308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_666 :
    Nat :=
  Nat.add ec9403_3318_1_549 ec9403_3318_1_328

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_670 :
    Nat :=
  Nat.add ec9403_3318_1_418 ec9403_3318_1_506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_672 :
    Nat :=
  ec9403_3318_1_349 ec9403_3318_1_561

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_694 :
    Nat :=
  ec9403_3318_1_57 ec9403_3318_1_670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_715 :
    Nat :=
  Nat.add ec9403_3318_1_623 ec9403_3318_1_398

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_717 :
    Nat :=
  Nat.add ec9403_3318_1_611 ec9403_3318_1_391

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_718 :
    Nat :=
  Nat.add ec9403_3318_1_622 ec9403_3318_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_719 :
    Nat :=
  ec9403_3318_1_353 ec9403_3318_1_639

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_723 :
    Nat :=
  Nat.add ec9403_3318_1_591 ec9403_3318_1_421

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_734 :
    Nat :=
  ec9403_3318_1_353 ec9403_3318_1_648

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_735 :
    Nat :=
  Nat.add ec9403_3318_1_455 ec9403_3318_1_588

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_737 :
    Nat :=
  ec9403_3318_1_408 ec9403_3318_1_637

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_740 :
    Nat :=
  ec9403_3318_1_57 ec9403_3318_1_717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_741 :
    Nat :=
  ec9403_3318_1_59 ec9403_3318_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_742 :
    Nat :=
  ec9403_3318_1_1 ec9403_3318_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_743 :
    Nat :=
  Nat.add ec9403_3318_1_619 ec9403_3318_1_433

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_812 :
    Nat :=
  ec9403_3318_1_543 ec9403_3318_1_666

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_837 :
    Nat :=
  Nat.add ec9403_3318_1_497 ec9403_3318_1_740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_838 :
    Nat :=
  Nat.add ec9403_3318_1_498 ec9403_3318_1_741

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_848 :
    Nat :=
  Nat.add ec9403_3318_1_579 ec9403_3318_1_715

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_859 :
    Nat :=
  Nat.add ec9403_3318_1_578 ec9403_3318_1_742

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end


