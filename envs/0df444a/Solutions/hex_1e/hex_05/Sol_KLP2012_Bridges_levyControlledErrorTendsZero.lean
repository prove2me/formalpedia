-- Prove2me | solution 1 for KLP2012.Bridges.levyControlledErrorTendsZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:34:00.348411+00:00
-- url     : https://prove2.me/submissions/24aef314-9aee-4d57-8f84-7bfd333e2abc

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (M L δ : ℝ) (hM : 0≤M) (hL : 0≤L) (hδ : 0≤δ) :
    Tendsto (fun t : ℝ≥0=>∫ ω,min (2*M) (L*(‖X.X t ω‖+δ*(t:ℝ))) ∂P)
      (𝓝 0) (𝓝 0) := by
  haveI := X.isProbability
  let F (t : ℝ≥0) (ω : Ω) := min (2*M) (L*(‖X.X t ω‖+δ*(t:ℝ)))
  have hf (t : ℝ≥0) : AEStronglyMeasurable (F t) P := by
    have hm := (X.adapted t).mono (𝓕.le t) le_rfl
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    fun_prop
  have hDom (t : ℝ≥0) (ω : Ω) : ‖F t ω‖≤2*M := by
    have h : 0≤ F t ω := le_min (by positivity) (mul_nonneg hL
      (add_nonneg (norm_nonneg _) (mul_nonneg hδ t.2)))
    rw [Real.norm_eq_abs,abs_of_nonneg h]
    exact min_le_left _ _
  have hLim (ω : Ω) : Tendsto (fun t=>F t ω) (𝓝 0) (𝓝 0) := by
    have ht := X.rightCont ω 0
    rw [Ici_zero_eq_univ,continuousWithinAt_univ] at ht
    have ht0 : Tendsto (fun t=>X.X t ω) (𝓝 0) (𝓝 0) := by simpa only [X.X_zero] using ht.tendsto
    have hc : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝 0) (𝓝 0) :=
      NNReal.continuous_coe.tendsto 0
    have K := (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0=>2*M) (𝓝 0) (𝓝 (2*M))).min ((ht0.norm.add (hc.const_mul δ)).const_mul L)
    simpa only [F,norm_zero,mul_zero,add_zero,min_eq_right (mul_nonneg (by norm_num : 0≤(2:ℝ)) hM)]
      using K
  change Tendsto (fun t=>∫ ω,F t ω ∂P) _ _
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : Ω=>2*M)
    (Eventually.of_forall hf) (Eventually.of_forall (fun t=>ae_of_all P (hDom t)))
    (integrable_const _) (ae_of_all P hLim)
