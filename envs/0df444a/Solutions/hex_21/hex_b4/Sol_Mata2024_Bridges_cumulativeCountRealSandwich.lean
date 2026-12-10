-- Prove2me | solution 1 for Mata2024.Bridges.cumulativeCountRealSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:15.462971+00:00
-- url     : https://prove2.me/submissions/cbac9e92-6099-496b-afee-fdfe0d600300

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A)
    (U V X Y : A → ℝ≥0∞) (L R : A → ℝ)
    (hU : ∀ᵐ a ∂μ,U a ≠ ⊤) (hV : ∀ᵐ a ∂μ,V a ≠ ⊤)
   
    (h : ∀ᵐ a ∂μ, 0≤L a ∧ 0≤R a ∧
      X a≤ENNReal.ofReal (L a) ∧ ENNReal.ofReal (L a)≤U a ∧
      Y a≤ENNReal.ofReal (R a) ∧ ENNReal.ofReal (R a)≤V a) :
    ∀ᵐ a ∂μ, (X a).toReal≤L a ∧ L a≤(U a).toReal ∧
      (Y a).toReal≤R a ∧ R a≤(V a).toReal := by
  filter_upwards [h,hU,hV] with a H HU HV
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal H.1] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H.2.2.1
  · simpa only [ENNReal.toReal_ofReal H.1] using ENNReal.toReal_mono HU H.2.2.2.1
  · simpa only [ENNReal.toReal_ofReal H.2.1] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H.2.2.2.2.1
  · simpa only [ENNReal.toReal_ofReal H.2.1] using ENNReal.toReal_mono HV H.2.2.2.2.2
