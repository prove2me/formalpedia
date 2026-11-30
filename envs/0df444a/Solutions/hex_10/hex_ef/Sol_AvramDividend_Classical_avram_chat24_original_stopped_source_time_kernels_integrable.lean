-- Prove2me | solution 1 for AvramDividend.Classical.avram_chat24_original_stopped_source_time_kernels_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T14:26:37.705206+00:00
-- url     : https://prove2.me/submissions/c0e7e1ff-2f9c-408e-85ca-9bb4ad241093

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_92.hex_88.Thm_AvramDividend_Classical_avram_chat24_occupation_bind_sections_integrable_public
import Theorems.hex_dc.hex_d5.Thm_AvramDividend_Classical_avram_chat24_predictable_section_measurable_public
import Theorems.hex_39.hex_ab.Thm_AvramDividend_Classical_avram_chat24_finite_clock_guarded_continuous_kernel_public
import Theorems.hex_fd.hex_94.Thm_AvramDividend_Classical_avram_wave5_02a_original_rightcont_predictable_kernel_measurable
import Theorems.hex_95.hex_f3.Thm_AvramDividend_Classical_avram_wave5_p1_original_predictable_sample_mark_lift_measurable
import Theorems.hex_43.hex_4a.Thm_AvramDividend_Classical_avram_chat24_actual_stopped_kernel_occupation_and_compact_regularities_public

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T)
    (hTop : C = ⊤) (δ : ℝ) (hδ : 0 < δ) :
    let S : ℝ≥0 := ⟨T, hT⟩
    let a : ℝ := min δ 1 / 2
    let b : ℝ := x + δ + T * X.drift + 1
    let τ : Ω → ℝ≥0 := fun ω =>
      (min (ruinTime X x D ω) (S : ℝ≥0∞)).toNNReal
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => (x + δ) + X.X s p.2 - rightLimit D s p.2) p.1
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) ∧
          Y p.1 ∈ Icc a b ∧ p.2 < 0 then
        Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (Y p.1 + p.2) - w (Y p.1)) else 0
    let μ : Measure ℝ≥0 :=
      (((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal)
    let K : Ω → ℝ≥0 → ℝ := fun ω B =>
      (∫⁻ t in Ico (0 : ℝ) (B : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    let V : Ω → ℝ≥0 → ℝ := fun ω B =>
      Real.exp (-(q * (B : ℝ))) * w (riskProcess X x D B ω + δ)
    let R : Ω → ℝ≥0 → ℝ := fun ω B =>
      (∫ p, if (p.1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧
          Y (p.1, ω) ∈ Icc a b ∧ p.2 < 0 then
        Real.exp (-(q * (p.1 : ℝ))) *
          (w (Y (p.1, ω) + p.2) - w (Y (p.1, ω))) else 0 ∂(NX ω)) +
      (∫ t, if (t : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧ Y (t, ω) ∈ Icc a b then
        Real.exp (-(q * (t : ℝ))) *
          (X.drift * deriv w (Y (t, ω)) - q * w (Y (t, ω))) else 0 ∂μ)
    let Kstop : Ω → ℝ := fun ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    let J : Ω → ℝ := fun ω =>
      let z : ℝ := X.X (τ ω) ω - Function.leftLim (fun t : ℝ≥0 => X.X t ω) (τ ω)
      if Y (τ ω, ω) ∈ Icc a b ∧ z < 0 then
        Real.exp (-(q * (τ ω : ℝ))) * (w (Y (τ ω, ω) + z) - w (Y (τ ω, ω))) else 0
    ∀ᵐ ω ∂P,
      Integrable (fun p : ℝ≥0 × ℝ => H ((p.1, ω), p.2)) (NX ω) ∧
      Integrable (fun t : ℝ≥0 =>
        if (t : ℝ≥0∞) ≤ (τ ω : ℝ≥0∞) ∧ Y (t, ω) ∈ Icc a b then
          Real.exp (-(q * (t : ℝ))) * (X.drift * deriv w (Y (t, ω)) - q * w (Y (t, ω))) else 0) μ := by
  classical
  intro S a b τ Y NX H μ K V R Kstop J
  letI : IsProbabilityMeasure P := X.isProbability
  let Ξ : Ω → @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _ 𝓕.rightCont.predictable (inferInstance : MeasurableSpace ℝ)) :=
    fun ω => @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ) inferInstance
      (@Prod.instMeasurableSpace _ _ 𝓕.rightCont.predictable (inferInstance : MeasurableSpace ℝ))
      (fun p => ((p.1, ω), p.2)) (NX ω)
  obtain ⟨hab, hYm, hf, hHm, hHi⟩ :=
    avram_chat24_actual_stopped_kernel_occupation_and_compact_regularities_public X hX hBV q hq w C
      hw_cont hw_neg hw_smooth x hx D hD T hT hTop δ hδ
  letI : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
    @Prod.instMeasurableSpace _ _ 𝓕.rightCont.predictable (inferInstance : MeasurableSpace ℝ)
  have hs := avram_chat24_occupation_bind_sections_integrable_public P Ξ
    (avram_wave5_02a_original_rightcont_predictable_kernel_measurable X Ξ (fun _ => rfl)) H hHm hHi
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  filter_upwards [hs] with ω hω
  refine ⟨(integrable_map_measure hω.aestronglyMeasurable
    (avram_wave5_p1_original_predictable_sample_mark_lift_measurable 𝓕.rightCont ω).aemeasurable).mp hω, ?_⟩
  simpa only [ENNReal.coe_le_coe] using avram_chat24_finite_clock_guarded_continuous_kernel_public μ
    (fun t => Y (t, ω)) (hYm.comp (avram_chat24_predictable_section_measurable_public 𝓕.rightCont ω))
    a b hab (fun y => X.drift * deriv w y - q * w y) hf q hq.le (τ ω)
