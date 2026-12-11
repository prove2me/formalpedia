-- Prove2me | solution 1 for Loeffen2008.Bridges.compactNonnegativeC1Approx
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:57:16.143105+00:00
-- url     : https://prove2.me/submissions/b8354810-fe11-45e0-96a9-cc385d7b5d15

import Mathlib
open MeasureTheory Set Filter Function Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hn : ∀ t, 0 ≤ f t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t, |g t-f t| ≤ ε) ∧
      (∀ t, |deriv g t-deriv f t| ≤ ε) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hfc' := hfc.uniformContinuous_of_continuous hf.continuous
  have hDf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hD' := hfc.deriv.uniformContinuous_of_continuous hDf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hfc' ε hε
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuous_iff.mp hD' ε hε
  let r := min δ η
  have hr : 0 < r := lt_min hδ hη
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let k := φ.normed (volume : Measure ℝ)
  let g := k ⋆[L,volume] f
  have hkg : HasCompactSupport k := φ.hasCompactSupport_normed
  have hkc : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hK0 : LocallyIntegrable k volume := hkc.continuous.locallyIntegrable
  have hF0 : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hg : ContDiff ℝ ∞ g := hkg.contDiff_convolution_left L hkc hF0
  have hDg (t : ℝ) : deriv g t = (k ⋆[L,volume] (deriv f)) t :=
    (hfc.hasDerivAt_convolution_right L hK0 hf t).deriv
  refine ⟨g,hg,hkg.convolution L hfc,?_,?_,?_⟩
  · intro t
    change 0 ≤ ∫ z, L (k z) (f (t-z))
    apply integral_nonneg
    intro z
    change 0 ≤ k z * f (t-z)
    exact mul_nonneg (φ.nonneg_normed z) (hn _)
  · intro t
    have H := φ.dist_normed_convolution_le (μ := volume) (x₀ := t)
      hf.continuous.aestronglyMeasurable (ε := ε)
      (fun z hz => (hd (hz.trans_le (min_le_left δ η))).le)
    simpa [Real.dist_eq,g,k,L] using H
  · intro t
    have H := φ.dist_normed_convolution_le (μ := volume) (x₀ := t)
      hDf.aestronglyMeasurable (ε := ε)
      (fun z hz => (he (hz.trans_le (min_le_right δ η))).le)
    simpa [Real.dist_eq,hDg,k,L] using H
