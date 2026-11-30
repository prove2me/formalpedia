-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_06_original_intrinsic_marked_compensator_summable_L2_limit_and_band_means
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T20:13:20.365551+00:00
-- url     : https://prove2.me/submissions/ba646911-4e1e-4ec8-8e94-8669882d8336

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d5.hex_f8.Thm_AvramDividend_Classical_avram_wave7_06_original_summable_L2_step_differences_centered_limit

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal

/-- Source-faithful marked jump truncations with actual P-square-integrable
representatives have zero bandwise compensated mean and a centred L² limit
when their original-space step distances are summable. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (NX : Ω → Measure (ℝ≥0 × ℝ))
    (hNX : ∀ ω, NX ω =
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))))
    (clock : Measure ℝ≥0)
    (G : ((ℝ≥0 × Ω) × ℝ) → ℝ)
    (B : ℕ → Set ((ℝ≥0 × Ω) × ℝ))
    (M : ℕ → Lp ℝ (2 : ℝ≥0∞) P)
    (hRep : ∀ n, (M n : Ω → ℝ) =ᵐ[P] fun ω =>
      (∫ p, (B n).indicator G ((p.1, ω), p.2) ∂(NX ω)) -
        ∫ t, ∫ z, (B n).indicator G ((t, ω), z) ∂X.ν ∂clock)
    (hSteps : Summable (fun k => dist (M k) (M (k + 1))))
    (hCentered : ∀ k, (∫ ω, M k ω ∂P) = 0) :
    (∀ n, (∫ ω,
      ((∫ p, (B n).indicator G ((p.1, ω), p.2) ∂(NX ω)) -
        ∫ t, ∫ z, (B n).indicator G ((t, ω), z) ∂X.ν ∂clock) ∂P) = 0) ∧
    ∃ L : Lp ℝ (2 : ℝ≥0∞) P,
      Tendsto M Filter.atTop (𝓝 L) ∧
      (∫ ω, L ω ∂P) = 0 := by
  constructor
  · intro n
    calc
      (∫ ω, ((∫ p, (B n).indicator G ((p.1, ω), p.2) ∂(NX ω)) -
          ∫ t, ∫ z, (B n).indicator G ((t, ω), z) ∂X.ν ∂clock) ∂P)
          = ∫ ω, M n ω ∂P := integral_congr_ae (hRep n).symm
      _ = 0 := hCentered n
  · exact avram_wave7_06_original_summable_L2_step_differences_centered_limit
      X M hSteps hCentered
