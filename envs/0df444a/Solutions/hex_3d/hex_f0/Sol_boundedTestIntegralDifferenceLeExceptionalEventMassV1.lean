-- Prove2me | solution 1 for boundedTestIntegralDifferenceLeExceptionalEventMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:57:53.330895+00:00
-- url     : https://prove2.me/submissions/b656872d-1453-4a11-bd54-03f80cf622c6

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set Ω) (hA : MeasurableSet A) (f g : Ω → ℝ)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfb : ∀ᵐ w ∂P, f w ∈ Icc 0 1) (hgb : ∀ᵐ w ∂P, g w ∈ Icc 0 1)
    (heq : ∀ᵐ w ∂P, w ∉ A → f w = g w) :
    |(∫ w, f w ∂P) - (∫ w, g w ∂P)| ≤ P.real A := by
  have boundedIntegrable (h : Ω → ℝ) (hh : AEMeasurable h P)
      (hb : ∀ᵐ w ∂P, h w ∈ Icc 0 1) : Integrable h P := by
    apply (integrable_const (1 : ℝ)).mono' hh.aestronglyMeasurable
    exact hb.mono fun w hw => by simpa only [Real.norm_of_nonneg hw.1] using hw.2
  have fi := boundedIntegrable f hf hfb
  have gi := boundedIntegrable g hg hgb
  let I := A.indicator (fun _ : Ω => (1 : ℝ))
  have hi : Integrable I P := (integrable_const (1 : ℝ)).indicator hA
  have hle : ∀ᵐ w ∂P, ‖f w - g w‖ ≤ I w := by
    filter_upwards [hfb,hgb,heq] with w hfw hgw hew
    by_cases hw : w ∈ A
    · rw [show I w = 1 from Set.indicator_of_mem hw _, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hfw.1,hgw.2],by linarith [hfw.2,hgw.1]⟩
    · simp [I,hw,hew hw]
  rw [← integral_sub fi gi]
  calc
    _ ≤ ∫ w, ‖f w - g w‖ ∂P := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun w => f w-g w) (μ := P))
    _ ≤ ∫ w, I w ∂P := integral_mono_ae (fi.sub gi).norm hi hle
    _ = P.real A := by
      dsimp only [I]
      rw [integral_indicator hA, integral_const]
      simp [Measure.real]
