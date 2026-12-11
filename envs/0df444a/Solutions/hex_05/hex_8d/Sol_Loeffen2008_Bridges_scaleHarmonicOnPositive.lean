-- Prove2me | solution 1 for Loeffen2008.Bridges.scaleHarmonicOnPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:33:08.768052+00:00
-- url     : https://prove2.me/submissions/793252c0-78a8-489f-8690-550aa1356a16

import Theorems.hex_24.hex_e2.Thm_Loeffen2008_Bridges_scaleHarmonicResidualBV
import Theorems.hex_67.hex_55.Thm_Loeffen2008_Bridges_scaleHarmonicResidualUBV
import Mathlib
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))

    : ∀ x : ℝ, 0 < x → X.GeneratorIntegrable W x ∧
        X.generator W x - q*W x = 0 := by
  have generatorDomainOfRegularity : ∀ (f : ℝ → ℝ) (hz : ∀ x < 0, f x = 0)
    (hc : ContinuousOn f (Ici 0))
    (hreg : ContDiffOn ℝ 1 f (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 f (Ioi 0))),
  ∀ x > 0, X.GeneratorIntegrable f x := by
    intro f hz hc hreg
    classical
    have hm : Measurable f := by
      convert hc.measurable_piecewise (g := fun _ : ℝ => (0:ℝ)) continuousOn_const measurableSet_Ici using 1
      ext x
      by_cases h : 0 ≤ x
      · simp [Set.piecewise,h]
      · simp [Set.piecewise,h,hz x (lt_of_not_ge h)]
    have hQ : Integrable (fun z : ℝ => min 1 (z^2)) X.ν := by
      refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 X.ν_integrable⟩
      intro z
      positivity
    intro x hx
    have hJ : Measurable (SpectrallyNegativeLevy.generatorIntegrand f x) := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      have hcut : MeasurableSet (Ioo (-1 : ℝ) 1) := measurableSet_Ioo
      fun_prop
    by_cases hb : X.BoundedVariation
    · have H : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) X.ν := by
        exact ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => abs_nonneg z))).2 hb.2⟩
      have HI := (H.integrable_indicator measurableSet_Ioo).add hQ
      have hL : IntegrableOn (fun z : ℝ => min 1 |z|) (Iio (0 : ℝ)) X.ν := by
        apply HI.integrableOn.mono' (by fun_prop)
        filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with z hz0
        have hz' : z < 0 := hz0
        change ‖min 1 |z|‖ ≤ (Ioo (-1 : ℝ) 0).indicator (fun z => |z|) z + min 1 (z^2)
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        by_cases h : -1 < z
        · rw [indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 0 from ⟨h,hz'⟩)]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
        · have h' : (1 : ℝ) ≤ |z| := by rw [abs_of_neg hz']; linarith
          have hh : (1 : ℝ) ≤ z^2 := by nlinarith
          rw [min_eq_left h',min_eq_left hh,indicator_of_notMem (fun hz' => h hz'.1),zero_add]
      obtain ⟨C,hC,hbnd⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
        f hz hc x x hx le_rfl hreg.1 1 (Or.inl rfl) (by omega)
      apply (hL.const_mul C).mono' hJ.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz0
      simpa only [pow_one] using hbnd x ⟨le_rfl,le_rfl⟩ z hz0
    · obtain ⟨C,hC,hbnd⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
        f hz hc x x hx le_rfl hreg.1 2 (Or.inr rfl) (fun _ => hreg.2 hb)
      apply (hQ.integrableOn.const_mul C).mono' hJ.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz0
      simpa only [sq_abs] using hbnd x ⟨le_rfl,le_rfl⟩ z hz0
  intro x hx
  refine ⟨generatorDomainOfRegularity W hW.1 hW.2.2.1 hreg x hx,?_⟩
  by_cases hb : X.BoundedVariation
  · exact Loeffen2008.Bridges.scaleHarmonicResidualBV X hX hcomplete q hq W hW hb hreg.1 x hx
  · exact Loeffen2008.Bridges.scaleHarmonicResidualUBV X hX hcomplete q hq W hW hb (hreg.2 hb) x hx
