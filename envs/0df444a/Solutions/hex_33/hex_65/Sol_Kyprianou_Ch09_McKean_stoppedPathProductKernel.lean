-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.stoppedPathProductKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:40:54.980901+00:00
-- url     : https://prove2.me/submissions/c7a55dba-d360-4950-8c91-9f62fd35973a

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Once the stopped-state/future-path product law is known, a nonnegative
test against an independent auxiliary horizon can be evaluated against
an independent future and clock conditional on the stopped state. -/
theorem solution {Ω A S E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace E] (μ : Measure Ω)
    (ρ : Measure S) [SFinite ρ] (ν : Measure E) [SFinite ν]
    (U : Ω → A) (Z : Ω → S) (hU : AEMeasurable U μ) (hZ : AEMeasurable Z μ)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) = (μ.map U).prod ρ)
    (B : A → ℝ≥0∞) (hB : Measurable B) (H : (A × S) × E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, B (U ω) * (∫⁻ e, H ((U ω, Z ω), e) ∂ν) ∂μ) =
    ∫⁻ ω, B (U ω) * (∫⁻ z, ∫⁻ e, H ((U ω,z), e) ∂ν ∂ρ) ∂μ := by
  let K : A × S → ℝ≥0∞ := fun p => ∫⁻ e, H (p,e) ∂ν
  have hK : Measurable K := hH.lintegral_prod_right'
  let J : A × S → ℝ≥0∞ := fun p => B p.1 * K p
  have hJ : Measurable J := (hB.comp measurable_fst).mul hK
  let L : A → ℝ≥0∞ := fun r => ∫⁻ z, K (r,z) ∂ρ
  have hL : Measurable L := hK.lintegral_prod_right'
  change (∫⁻ ω, J (U ω, Z ω) ∂μ) = ∫⁻ ω, B (U ω) * L (U ω) ∂μ
  rw [← lintegral_map' hJ.aemeasurable (hU.prodMk hZ), hLaw,
    lintegral_prod J hJ.aemeasurable]
  have hBL : Measurable (fun r => B r * L r) := hB.mul hL
  rw [← lintegral_map' hBL.aemeasurable hU]
  apply lintegral_congr
  intro r
  change (∫⁻ y, B r * K (r,y) ∂ρ) = (B r) * ∫⁻ y, K (r,y) ∂ρ
  have hKr : Measurable (fun y : S => K (r,y)) := hK.comp (measurable_const.prodMk measurable_id)
  exact lintegral_const_mul (B r) hKr
