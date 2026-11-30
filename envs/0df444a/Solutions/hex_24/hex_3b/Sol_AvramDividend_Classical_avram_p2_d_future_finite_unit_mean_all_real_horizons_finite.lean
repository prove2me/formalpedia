-- Prove2me | solution 1 for AvramDividend.Classical.avram_p2_d_future_finite_unit_mean_all_real_horizons_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T19:31:51.565587+00:00
-- url     : https://prove2.me/submissions/fd20873c-ea46-4f1f-a53e-8a97185b703b

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_98.hex_ec.Thm_AvramDividend_Classical_avram_p2_d_future_expected_count_integer_horizon_bound

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- Finite original marked jump-count expectation on (0,1] gives finite
expectation on any bounded real physical horizon. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (B : Set ℝ) (hB : MeasurableSet B)
    (t : ℝ≥0)
    (hunit : (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 (1 : ℝ≥0) ×ˢ B) ∂P) < ⊤) :
    (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 t ×ˢ B) ∂P) < ⊤ := by
  obtain ⟨n, htn⟩ := exists_nat_gt t
  have hBound :=
    avram_p2_d_future_expected_count_integer_horizon_bound X B hB t n htn.le
  have hFinite : (n : ℝ≥0∞) * (∫⁻ ω, ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 (1 : ℝ≥0) ×ˢ B) ∂P) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hunit
  exact lt_of_le_of_lt hBound hFinite
