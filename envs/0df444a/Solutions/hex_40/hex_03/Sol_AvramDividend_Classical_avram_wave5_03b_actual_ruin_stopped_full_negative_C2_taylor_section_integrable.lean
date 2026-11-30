-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_section_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T10:18:23.822836+00:00
-- url     : https://prove2.me/submissions/f85a10ef-bf49-4776-93c3-7463830e0815

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_5e.hex_ef.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_source_taylor_L1_envelope
import Theorems.hex_b6.hex_2d.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_compensated_taylor_L2

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- The actual prepayment and ruin-stopped original-source full negative
nonlinear Taylor kernel has signed Lévy integrals at every time-sample point,
without global monotonicity of the test function. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    ∀ p : ℝ≥0 × Ω,
      Integrable (fun z : ℝ => HS (p,z)) (X.ν.restrict (Iio (0 : ℝ))) := by
  let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
    (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
  let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if Y p.1 ∈ Icc (u + δ) v then
      w (Y p.1 + p.2) - w (Y p.1) else 0) -
    (if -1 < p.2 then
      p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
      else 0)
  let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
  change ∀ p : ℝ≥0 × Ω,
    Integrable (fun z : ℝ => HS (p,z)) (X.ν.restrict (Iio (0 : ℝ)))
  obtain ⟨M, hM, hglobal⟩ :=
    avram_wave5_03b_actual_ruin_stopped_full_negative_C2_source_taylor_L1_envelope
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
  let μ0 : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable) := 0
  have hμ0 : μ0 Set.univ < ⊤ := by simp [μ0]
  have hpred : Measurable[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)] HS :=
    (avram_wave5_03b_actual_ruin_stopped_compensated_taylor_L2
      X x D hD w 0 C u v δ hw hw_cont hw_neg
      hu (by linarith) hv (le_of_lt hu)
      hδ hδone (le_of_lt huv) μ0 hμ0).1
  have hmin_meas :
      AEStronglyMeasurable (fun z : ℝ => min 1 (z ^ 2)) X.ν := by
    fun_prop
  have hmin_nonneg :
      0 ≤ᵐ[X.ν] (fun z : ℝ => min 1 (z ^ 2)) := by
    filter_upwards with z
    positivity
  have hmin_full :
      Integrable (fun z : ℝ => min 1 (z ^ 2)) X.ν :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
       hmin_meas hmin_nonneg).mp (ne_of_lt X.ν_integrable)
  have hmin : Integrable (fun z : ℝ => min 1 (z ^ 2))
      (X.ν.restrict (Iio (0:ℝ))) :=
    hmin_full.mono_measure Measure.restrict_le_self
  have hcontrol :
      Integrable (fun z : ℝ => M * min 1 (z ^ 2))
        (X.ν.restrict (Iio (0 : ℝ))) :=
    hmin.const_mul M
  intro p
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  letI : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
    (𝓕.rightCont.predictable).prod (inferInstance : MeasurableSpace ℝ)
  have hpair : Measurable (fun z : ℝ => (p,z)) := by fun_prop
  have hsection : AEStronglyMeasurable
      (fun z : ℝ => HS (p,z)) (X.ν.restrict (Iio (0 : ℝ))) :=
    (hpred.comp hpair).aestronglyMeasurable
  have hnorm : ∀ᵐ z ∂(X.ν.restrict (Iio (0 : ℝ))),
      ‖HS (p,z)‖ ≤ M * min 1 (z ^ 2) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict
      (μ := X.ν) measurableSet_Iio] with z hz
    rw [Real.norm_eq_abs]
    exact hglobal p z hz
  exact hcontrol.mono' hsection hnorm
