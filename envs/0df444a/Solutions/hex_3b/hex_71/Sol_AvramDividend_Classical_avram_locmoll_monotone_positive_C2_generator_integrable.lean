-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_monotone_positive_C2_generator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:54:54.599238+00:00
-- url     : https://prove2.me/submissions/e4c2c58e-2e22-4910-9bb9-c2068c47b84b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_bd.hex_68.Thm_AvramDividend_Classical_avram_locmoll_uniform_negative_jump_min_sq
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- The local quadratic envelope gives an integrable generator at each positive point. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (V : ℝ → ℝ) (hVmono : Monotone V) (hVnonneg : ∀ t, 0 ≤ V t)
    (hV : ContDiffOn ℝ 2 V (Ioi 0)) (y : ℝ) (hy : 0 < y) :
    X.GeneratorIntegrable V y := by
  obtain ⟨K,hK,hb⟩ := avram_locmoll_uniform_negative_jump_min_sq X V
    (y+2) (y/2) (y+1) (by linarith) (by linarith) (by linarith)
    hVmono hVnonneg (hV.mono (fun t ht => ht.1))
  have hm : Integrable (fun z : ℝ => min 1 (z^2)) X.ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : AEStronglyMeasurable (fun z : ℝ => min 1 (z^2)) X.ν)
      (Filter.Eventually.of_forall (fun z => by positivity))).mp (ne_of_lt X.ν_integrable)
  let ν := X.ν.restrict (Iio 0)
  have hmeas : Measurable (SpectrallyNegativeLevy.generatorIntegrand V y) := by
    have hVm := hVmono.measurable
    have htrunc : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Ioo
    unfold SpectrallyNegativeLevy.generatorIntegrand
    fun_prop
  apply ((hm.mono_measure (Measure.restrict_le_self : ν ≤ X.ν)).const_mul K).mono
    hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
  have hz' : z < 0 := hz
  have h := hb y (by constructor <;> linarith) z hz'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ K * min 1 (z^2))]
  simpa only [Real.norm_eq_abs] using h
