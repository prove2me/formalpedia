-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_capped_cross_expectation_vanish
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:57:08.879904+00:00
-- url     : https://prove2.me/submissions/1df616d6-f741-472d-b462-1d3dd6178e06

import Mathlib
import Theorems.hex_2e.hex_ea.Thm_AvramDividend_Classical_avram_locmoll_band_capped_cross_pathwise
import Theorems.hex_df.hex_69.Thm_AvramDividend_Classical_avram_locmoll_band_capped_source_integrable_envelope
import Theorems.hex_33.hex_d0.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_measurable
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    Tendsto (fun n => (∫ ω, Source n ω ∂P) - (∫ ω, Raw n ω ∂P)) atTop (𝓝 0) := by
  intro f Source Raw
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨B,hB,hd,hlim⟩ := avram_locmoll_band_capped_cross_pathwise X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  obtain ⟨A,hA,hSm,hSd⟩ := avram_locmoll_band_capped_source_integrable_envelope X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  have hSi (n : ℕ) : Integrable (Source n) P := hA.mono' (hSm n) (hSd n)
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  have hDm (t : ℝ≥0) : Measurable (fun ω => rightLimit D t ω) :=
    dividendStrategy_rightLimit_measurable D hD.1.1 t
  have hfm : Measurable f := (hg.continuous.comp (continuous_id.min continuous_const)).measurable
  have hRm (n : ℕ) : Measurable (Raw n) := by
    classical
    apply Finset.measurable_sum
    intro i hi
    have hs : MeasurableSet {ω : Ω | u n i < θ ω} := by
      simpa only [WithTop.coe_lt_coe] using
        (measurableSet_lt measurable_const hθm : MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
    exact Measurable.ite hs ((measurable_const.mul (hfm.comp ((measurable_const.add (hXm _)).sub (hDm _)))).sub
      (measurable_const.mul (hfm.comp ((measurable_const.add (hXm _)).sub (hDm _))))) measurable_const
  let Diff : ℕ → Ω → ℝ := fun n ω => Source n ω-Raw n ω
  have hm (n : ℕ) : AEStronglyMeasurable (Diff n) P := (hSm n).sub (hRm n).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ ω ∂P, ‖Diff n ω‖ ≤ B := Filter.Eventually.of_forall (hd n)
  have hDi (n : ℕ) : Integrable (Diff n) P := (integrable_const B).mono' (hm n) (hbd n)
  have hRi (n : ℕ) : Integrable (Raw n) P := by
    refine ((hSi n).sub (hDi n)).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [Diff]; ring
  have ht := tendsto_integral_of_dominated_convergence (fun _ : Ω => B) hm
    (integrable_const B) hbd (Filter.Eventually.of_forall hlim)
  have he (n : ℕ) : (∫ ω, Diff n ω ∂P) = (∫ ω, Source n ω ∂P)-(∫ ω, Raw n ω ∂P) :=
    integral_sub (hSi n) (hRi n)
  simpa only [integral_zero,he] using ht
