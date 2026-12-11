-- Prove2me | solution 1 for Loeffen2008.Bridges.compactVerificationOneStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:57:07.123132+00:00
-- url     : https://prove2.me/submissions/a981d009-ac23-43a6-a68e-2580f21669e9

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_64.hex_22.Thm_Renaud2019_Parisian_Bridges_compactTestGeneratorExpansion
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope

set_option autoImplicit false
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b A : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b) (hA : b ≤ A)
    (v f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hnonneg : ∀ t, 0 ≤ f t)
    (hf0 : ∀ t < 0, f t = 0) (hfA : ∀ t ≥ A, f t = 0)
    (hle : ∀ t, f t ≤ v t) (heq : ∀ t ∈ Icc a b, f =ᶠ[𝓝 t] v)
    (hHJB : ∀ t ∈ Icc a b, X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) :
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y ∈ Icc a b,
      Real.exp (-(q*h)) * (∫ ω, f (y+X.X h.toNNReal ω) ∂P) ≤ f y + h*ε := by
  let μ := X.ν.restrict (Iio (0:ℝ))
  have hQ : Integrable (fun z : ℝ => min 1 (z^2)) μ := by
    refine Integrable.integrableOn (μ := X.ν) ⟨(by fun_prop), ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => le_min zero_le_one (sq_nonneg z)))).2 X.ν_integrable
  obtain ⟨K,hK,hKB⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
    f hf0 hf.continuous.continuousOn a b ha hab (hf.contDiffOn.of_le (by norm_num))
      2 (Or.inr rfl) (fun _ => hf.contDiffOn)
  have hG (y : ℝ) (hy : y ∈ Icc a b) : X.generator f y ≤ q*f y := by
    have H := heq y hy
    have hval : f y = v y := H.eq_of_nhds
    have hder := H.deriv_eq
    have hder2 := H.iteratedDeriv_eq 2
    have hm : Measurable (SpectrallyNegativeLevy.generatorIntegrand f y) := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      have hc : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
      have hfm : Measurable f := hf.continuous.measurable
      fun_prop
    have hF : X.GeneratorIntegrable f y := by
      apply (hQ.const_mul K).mono' hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      simpa only [sq_abs] using hKB y hy z hz
    have hInt : (∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand f y z ∂X.ν) ≤
        (∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand v y z ∂X.ν) := by
      apply integral_mono_ae hF (hHJB y hy).1
      apply Eventually.of_forall
      intro z
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [hval,hder]
      linarith [hle (y+z)]
    have hGen : X.generator f y ≤ X.generator v y := by
      unfold SpectrallyNegativeLevy.generator
      rw [hder,hder2]
      linarith
    simpa only [hval] using hGen.trans (hHJB y hy).2
  intro ε hε
  have hb : 0 < b := ha.trans_le hab
  have hl (t : ℝ) (ht : t ≤ -A) : f t = 0 := hf0 t (by linarith)
  have hEst := Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion X f b A hb hA hf hl hfA ε hε
  filter_upwards [hEst,self_mem_nhdsWithin] with h hh h0
  have hpos : 0 < h := h0
  intro y hy
  have hy' : y ∈ Icc (-b) b := ⟨by linarith [hy.1],hy.2⟩
  have hstep := (abs_le.mp (hh y hy')).2
  have hraw : (∫ ω, f (y+X.X h.toNNReal ω) ∂P) ≤ (1+q*h)*f y+h*ε := by
    nlinarith [mul_le_mul_of_nonneg_left (hG y hy) hpos.le]
  have hE : 0 ≤ Real.exp (-(q*h)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(q*h)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq hpos.le))
  have hCoeff : Real.exp (-(q*h))*(1+q*h) ≤ 1 := by
    calc
      _ ≤ Real.exp (-(q*h))*Real.exp (q*h) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (q*h)) hE
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ Real.exp (-(q*h))*((1+q*h)*f y+h*ε) := mul_le_mul_of_nonneg_left hraw hE
    _ ≤ f y+h*ε := by
      rw [mul_add,← mul_assoc]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff (hnonneg y))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hE1 (mul_nonneg hpos.le hε.le))
