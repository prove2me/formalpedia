-- Prove2me | solution 1 for Kyprianou.Ch05.stoppedStateFutureDiscountedIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:46:40.36199+00:00
-- url     : https://prove2.me/submissions/4b185b76-ae10-4f4b-96f7-51b0ccda7047

import Mathlib
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- Integrate the discount and future payoff against the stopped-state/future joint law. Tonelli and the constant-factor identity give the expected future payoff conditional on the state. -/
theorem solution
    {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν]
    (H : Ω → E) (Y : Ω → F)
    (hH : AEMeasurable H μ) (hY : AEMeasurable Y μ)
    (hLaw : Measure.map (fun ω => (H ω, Y ω)) μ = (Measure.map H μ).prod ν)
    (D : E → ℝ≥0∞) (hD : Measurable D)
    (g : E × F → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, D (H ω) * g (H ω, Y ω) ∂μ) =
      ∫⁻ ω, D (H ω) * (∫⁻ y, g (H ω, y) ∂ν) ∂μ := by
  let G : E × F → ℝ≥0∞ := fun p => D p.1 * g p
  have hG : Measurable G := (hD.comp measurable_fst).mul hg
  have hI : Measurable (fun e => D e * ∫⁻ y, g (e, y) ∂ν) :=
    hD.mul hg.lintegral_prod_right'
  calc
    _ = ∫⁻ p, G p ∂Measure.map (fun ω => (H ω, Y ω)) μ :=
      (lintegral_map' hG.aemeasurable (hH.prodMk hY)).symm
    _ = ∫⁻ p, G p ∂(Measure.map H μ).prod ν := by rw [hLaw]
    _ = ∫⁻ e, ∫⁻ y, G (e, y) ∂ν ∂Measure.map H μ :=
      lintegral_prod G hG.aemeasurable
    _ = ∫⁻ e, D e * (∫⁻ y, g (e, y) ∂ν) ∂Measure.map H μ := by
      apply lintegral_congr
      intro e
      exact lintegral_const_mul (D e) (hg.comp measurable_prodMk_left)
    _ = _ := lintegral_map' hI.aemeasurable hH

