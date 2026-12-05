-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedRestartProductReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:44.141804+00:00
-- url     : https://prove2.me/submissions/ee38f50c-fc25-4d89-a00e-0a6ccd2e4b22

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Integrating a fresh-path reward against a stopped time/deficit pair
    preserves the stopped-time factor and replaces the fresh-path
    reward by its section expectation at the observed deficit. -/
theorem solution {Ω U V : Type} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ρ : Measure V) [IsProbabilityMeasure ρ]
    (R : Ω → U) (Z : Ω → ℝ) (Y : Ω → V)
    (hR : Measurable R) (hZ : Measurable Z) (hY : Measurable Y)
    (hLaw : μ.map (fun w => ((R w,Z w),Y w)) =
      (μ.map (fun w => (R w,Z w))).prod ρ)
    (hPos : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (W : U → ℝ≥0∞) (hW : Measurable W)
    (K : ℝ × V → ℝ≥0∞) (hK : Measurable K)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hF : ∀ z : ℝ, 0 ≤ z → (∫⁻ y, K (z,y) ∂ρ) = g z) :
    (∫⁻ w, W (R w) * K (Z w,Y w) ∂μ) =
      ∫⁻ w, W (R w) * g (Z w) ∂μ := by
  let P : Ω → U × ℝ := fun w => (R w,Z w)
  let m := μ.map P
  let F : (U × ℝ) × V → ℝ≥0∞ := fun p => W p.1.1 * K (p.1.2,p.2)
  let G : U × ℝ → ℝ≥0∞ := fun p => W p.1 * g p.2
  have hP : Measurable P := hR.prodMk hZ
  have hFm : Measurable F := (hW.comp measurable_fst.fst).mul
    (hK.comp (measurable_fst.snd.prodMk measurable_snd))
  have hGm : Measurable G := (hW.comp measurable_fst).mul (hg.comp measurable_snd)
  haveI : IsFiniteMeasure m := Measure.isFiniteMeasure_map μ P
  calc
    (∫⁻ w, W (R w) * K (Z w,Y w) ∂μ) = ∫⁻ p, F p ∂(m.prod ρ) := by
      change (∫⁻ w, F (P w,Y w) ∂μ) = _
      rw [← lintegral_map hFm (hP.prodMk hY), hLaw]
    _ = ∫⁻ p, G p ∂m := by
      rw [lintegral_prod _ hFm.aemeasurable]
      apply lintegral_congr_ae
      have hPos' : ∀ᵐ p ∂m, 0 ≤ p.2 :=
        (ae_map_iff hP.aemeasurable (measurableSet_le measurable_const measurable_snd)).mpr hPos
      filter_upwards [hPos'] with p hp
      change (∫⁻ y, W p.1 * K (p.2,y) ∂ρ) = W p.1 * g p.2
      have hMK : Measurable (fun y : V => K (p.2,y)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hMK, hF _ hp]
    _ = ∫⁻ w, W (R w) * g (Z w) ∂μ := lintegral_map hGm hP
