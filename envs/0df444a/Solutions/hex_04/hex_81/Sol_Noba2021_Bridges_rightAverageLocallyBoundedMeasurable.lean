-- Prove2me | solution 1 for Noba2021.Bridges.rightAverageLocallyBoundedMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:51.828616+00:00
-- url     : https://prove2.me/submissions/bb6f6fd0-9540-4af6-87e6-232692b4c59e

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : Measurable f) (ε : ℝ) (hε : 0<ε)
    (hB : ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |f x|≤C) :
    let A (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
    Measurable A ∧
    (∀ x ≥ 0, IntervalIntegrable (fun s => f (x+s)) volume ε (2*ε)) ∧
    ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |A x|≤C := by
  let A (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
  let m := (volume : Measure ℝ).restrict (Ioc ε (2*ε))
  haveI : IsFiniteMeasure m := ⟨by simp [m,Real.volume_Ioc]⟩
  have he : ε≤2*ε := by linarith
  have hM : Measurable (fun p : ℝ×ℝ => f (p.1+p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  have hA : Measurable A := by
    have H := (hM.stronglyMeasurable.integral_prod_right' (ν:=m)).measurable.div_const ε
    simpa only [A,m,intervalIntegral.integral_of_le he] using H
  have hI (x : ℝ) (hx : 0≤x) : IntervalIntegrable (fun s => f (x+s)) volume ε (2*ε) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le he]
    obtain ⟨C,hC,hb⟩ := hB (x+2*ε) (by linarith)
    refine Integrable.of_bound (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hb _ ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨hA,hI,fun B hB' => ?_⟩
  obtain ⟨C,hC,hBC⟩ := hB (B+2*ε) (by linarith)
  refine ⟨C,hC,fun x hx => ?_⟩
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=C) (a:=ε) (b:=2*ε) (f:=fun s => f (x+s)) (fun s hs => by
      rw [uIoc_of_le he] at hs
      rw [Real.norm_eq_abs]
      exact hBC _ ⟨by linarith [hx.1,hs.1],by linarith [hx.2,hs.2]⟩)
  rw [Real.norm_eq_abs,show 2*ε-ε=ε by ring,abs_of_pos hε] at H
  change |(∫ s in ε..2*ε,f (x+s))/ε|≤C
  rw [abs_div,abs_of_pos hε]
  exact (div_le_iff₀ hε).mpr (by simpa only [mul_comm] using H)
