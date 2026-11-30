-- Prove2me | solution 6 for AvramDividend.Classical.avram_wave4_04_source_intrinsic_jump_count_predictable_rectangle_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-04T07:18:13.498385+00:00
-- url     : https://prove2.me/submissions/87dfbc4b-77e7-4e7f-b50e-31462f2789c9

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_89.hex_36.Thm_AvramDividend_Classical_avram_p2_e_compensator_public_reciprocal_borel_cover
import Theorems.hex_ad.hex_d0.Thm_AvramDividend_Classical_avram_wave7_01_original_intrinsic_marked_rectangle_count_stationary_mean
import Theorems.hex_5c.hex_2e.Thm_AvramDividend_Classical_avram_p2_d_future_original_zero_origin_all_real_source_rate
import Theorems.hex_57.hex_f5.Thm_AvramDividend_Classical_avram_integration_original_unit_separated_negative_borel_levy_rate
import Theorems.hex_42.hex_39.Thm_AvramDividend_Classical_avram_wave7_01_source_borel_rate_from_separated_monotone_bands
import Theorems.hex_09.hex_11.Thm_AvramDividend_Classical_avram_p2_e_compensator_public_event_from_negative_rate

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- The actual predictable jump-count compensator reduces to the original
unit-horizon separated-negative rate and a proved all-horizon scaling law. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ ω in A,
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc s t ×ˢ B) ∂P) =
      P A * ((t - s : ℝ≥0) : ℝ≥0∞) * X.ν B := by
  obtain ⟨C, hCm, hCmono, hCover, hSep⟩ :=
    avram_p2_e_compensator_public_reciprocal_borel_cover B hB
  let N : Ω → Set ℝ → ℝ≥0∞ := fun ω D =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc s t ×ˢ D)
  have hs : s + (t - s) = t := by
    calc
      s + (t - s) = (t - s) + s := add_comm _ _
      _ = t := tsub_add_cancel_of_le hst
  have hBandRate : ∀ n,
      (∫⁻ ω, N ω (C n) ∂P) =
      ((t - s : ℝ≥0) : ℝ≥0∞) * X.ν (C n) := by
    intro n
    obtain ⟨ε, hε, hCsep⟩ := hSep n
    have hShift :=
      avram_wave7_01_original_intrinsic_marked_rectangle_count_stationary_mean
        X s (t - s) (C n) (hCm n)
    rw [hs] at hShift
    have hUnit :=
      avram_integration_original_unit_separated_negative_borel_levy_rate
        X (C n) (hCm n) ε hε hCsep
    have hScale :=
      avram_p2_d_future_original_zero_origin_all_real_source_rate
        X (C n) (hCm n) (t - s)
    rw [hUnit] at hScale
    exact hShift.trans hScale
  have hNegativeRate :=
    avram_wave7_01_source_borel_rate_from_separated_monotone_bands
      X s t hst (B ∩ Iio (0 : ℝ)) C hCm hCmono hCover hSep hBandRate
  exact avram_p2_e_compensator_public_event_from_negative_rate
    X s t hst A hA B hB hNegativeRate
