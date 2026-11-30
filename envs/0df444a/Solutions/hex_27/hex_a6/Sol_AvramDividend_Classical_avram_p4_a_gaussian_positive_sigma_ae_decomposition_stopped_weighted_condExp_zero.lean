-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_a_gaussian_positive_sigma_ae_decomposition_stopped_weighted_condExp_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T10:02:05.849618+00:00
-- url     : https://prove2.me/submissions/a06b6f4e-dd4c-45b3-969e-ce58948bc307

import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Tactic.Ring
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_51.Thm_AvramDividend_Classical_isStoppingTime_withTop_of_le_events
import Theorems.hex_c9.hex_82.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_gaussian_history_weighted_condExp_zero
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- A single a.s. all-time source decomposition suffices to transfer the
original stopped-history Gaussian conditional zero-mean identity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X Y : SpectrallyNegativeLevy P 𝓕)
    (hYν : Y.ν = 0) (_hYσ : Y.σ = X.σ)
    (Jsmall Jlarge : ℝ≥0 → Ω → ℝ)
    (hSourceDecomp : ∀ᵐ ω ∂P, ∀ (u : ℝ≥0),
      X.X u ω = (u : ℝ) * X.c +
        (Y.X u ω - (u : ℝ) * Y.c) + Jsmall u ω + Jlarge u ω)
    (_hσ : 0 < X.σ)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ s : ℝ≥0,
      MeasurableSet[𝓕.rightCont s] {ω : Ω | τ ω ≤ s})
    (T : ℝ≥0) (hbounded : ∀ ω, τ ω ≤ T)
    (h : ℝ≥0) (H : Ω → ℝ)
    (hH : Measurable[(isStoppingTime_withTop_of_le_events τ hτ).measurableSpace] H)
    (hProdI : Integrable (fun ω =>
      H ω * (X.X (τ ω + h) ω - ((τ ω + h) : ℝ) * X.c -
        Jsmall (τ ω + h) ω - Jlarge (τ ω + h) ω -
        (X.X (τ ω) ω - (τ ω : ℝ) * X.c -
         Jsmall (τ ω) ω - Jlarge (τ ω) ω))) P) :
    P[(fun ω => H ω *
      (X.X (τ ω + h) ω - ((τ ω + h) : ℝ) * X.c -
        Jsmall (τ ω + h) ω - Jlarge (τ ω + h) ω -
        (X.X (τ ω) ω - (τ ω : ℝ) * X.c -
         Jsmall (τ ω) ω - Jlarge (τ ω) ω))) |
      (isStoppingTime_withTop_of_le_events τ hτ).measurableSpace]
      =ᵐ[P] (fun _ => (0 : ℝ)) := by
  have hFnAE :
      (fun ω : Ω => H ω *
        (X.X (τ ω + h) ω - ((τ ω + h) : ℝ) * X.c -
          Jsmall (τ ω + h) ω - Jlarge (τ ω + h) ω -
          (X.X (τ ω) ω - (τ ω : ℝ) * X.c -
           Jsmall (τ ω) ω - Jlarge (τ ω) ω))) =ᵐ[P]
      (fun ω : Ω => H ω *
        (Y.X (τ ω + h) ω - Y.X (τ ω) ω - (h : ℝ) * Y.c)) := by
    filter_upwards [hSourceDecomp] with ω hω
    rw [hω (τ ω + h), hω (τ ω)]
    push_cast
    ring
  have hProdY : Integrable (fun ω => H ω *
      (Y.X (τ ω + h) ω - Y.X (τ ω) ω - (h : ℝ) * Y.c)) P :=
    hProdI.congr hFnAE
  have hZero :=
    avram_wave6_03_original_rightCont_stopped_gaussian_history_weighted_condExp_zero
      Y hYν τ hτ T hbounded h H hH hProdY
  exact (condExp_congr_ae (m := (isStoppingTime_withTop_of_le_events τ hτ).measurableSpace)
    hFnAE).trans hZero
