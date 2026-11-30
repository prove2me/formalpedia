-- Prove2me | solution 1 for AvramDividend.Classical.avram_b29_original_uniform_drift_only_positive_gap_source_certificate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-15T15:04:49.62121+00:00
-- url     : https://prove2.me/submissions/946111a1-d300-45f3-91e1-896f648647ad

import Mathlib
import Theorems.hex_73.hex_82.Thm_AvramDividend_Classical_avram_bvb_obstruction_original_nojump_tenth_clipped_cash_plus_terminal_lower
import Theorems.hex_da.hex_05.Thm_AvramDividend_Classical_avram_bvb_obstruction_original_linear_zero_barrier_physical_L_vanish
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω)
    (hDrift : X.drift = 1)
    (hPath : ∀ t : ℝ≥0, t ≤ (1 : ℝ≥0) →
      X.X t ω = (t : ℝ) * X.drift) :
    let D := barrierStrategy X 0 0
    let T : ℝ := 1 / 10
    let w : ℝ → ℝ := fun y => if y < 0 then 0 else 1 / 2 + y
    let u : ℕ → ℕ → ℝ≥0 := fun n i =>
      ⟨(1 / 10 : ℝ) * (i : ℝ) / ((n : ℝ) + 2), by positivity⟩
    let F : ℕ → ℝ := fun n =>
      (∫⁻ t in paymentTimes (ruinTime X 0 D ω) ∩
          Iio (T - T / ((n : ℝ) + 2)),
        ENNReal.ofReal (Real.exp (-t)) ∂(dividendMeasure D ω)).toReal +
        (if ((1 / 10 : ℝ≥0) : ℝ≥0∞) < ruinTime X 0 D ω then
          Real.exp (-T) * w (riskProcess X 0 D (1 / 10 : ℝ≥0) ω)
         else 0)
    let L : ℕ → ℝ := fun n =>
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => (0 : ℝ) + X.X t ω - rightLimit D t ω) (u n i)
      ∑ i ∈ Finset.range (n + 1),
        if (u n i : ℝ≥0∞) < ruinTime X 0 D ω ∧
            0 < Z i ∧ ENNReal.ofReal (Z i) < (1 : ℝ≥0∞) then
          Real.exp (-(u n i : ℝ)) *
            (X.drift * deriv w (Z i) - w (Z i)) *
            ((u n (i + 1) : ℝ) - (u n i : ℝ)) else 0
    (∀ n : ℕ, 4 ≤ n →
      (2 / 25 + 1 / 2 : ℝ) * Real.exp (-(1 / 10 : ℝ)) ≤ F n) ∧
    (∀ n : ℕ, L n = 0) := by
  dsimp
  let D := barrierStrategy X 0 0
  let T : ℝ := 1 / 10
  let w : ℝ → ℝ := fun y => if y < 0 then 0 else 1 / 2 + y
  let u : ℕ → ℕ → ℝ≥0 := fun n i =>
    ⟨(1 / 10 : ℝ) * (i : ℝ) / ((n : ℝ) + 2), by positivity⟩
  let F : ℕ → ℝ := fun n =>
    (∫⁻ t in paymentTimes (ruinTime X 0 D ω) ∩
        Iio (T - T / ((n : ℝ) + 2)),
      ENNReal.ofReal (Real.exp (-t)) ∂(dividendMeasure D ω)).toReal +
      (if ((1 / 10 : ℝ≥0) : ℝ≥0∞) < ruinTime X 0 D ω then
        Real.exp (-T) * w (riskProcess X 0 D (1 / 10 : ℝ≥0) ω)
       else 0)
  let L : ℕ → ℝ := fun n =>
    let Z : ℕ → ℝ := fun i => Function.leftLim
      (fun t : ℝ≥0 => (0 : ℝ) + X.X t ω - rightLimit D t ω) (u n i)
    ∑ i ∈ Finset.range (n + 1),
      if (u n i : ℝ≥0∞) < ruinTime X 0 D ω ∧
          0 < Z i ∧ ENNReal.ofReal (Z i) < (1 : ℝ≥0∞) then
        Real.exp (-(u n i : ℝ)) *
          (X.drift * deriv w (Z i) - w (Z i)) *
          ((u n (i + 1) : ℝ) - (u n i : ℝ)) else 0
  have hCash : ∀ n, 4 ≤ n →
      (2 / 25 + 1 / 2 : ℝ) * Real.exp (-T) ≤ F n := by
    intro n hn
    simpa only [F, D, T, w] using
      (avram_bvb_obstruction_original_nojump_tenth_clipped_cash_plus_terminal_lower
        X ω hDrift hPath n hn)
  have hLedger : ∀ n, L n = 0 := by
    intro n
    have hWithin : ∀ i ∈ Finset.range (n + 1), u n i ≤ 1 := by
      intro i hi
      change (1 / 10 : ℝ) * (i : ℝ) / ((n : ℝ) + 2) ≤ 1
      have hIndex : (i : ℝ) ≤ n := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hDenom : 0 < (n : ℝ) + 2 := by positivity
      apply (div_le_iff₀ hDenom).2
      nlinarith
    simpa only [L, D, one_mul] using
      (avram_bvb_obstruction_original_linear_zero_barrier_physical_L_vanish
        X ω hDrift hPath u n hWithin w 1 (1 : ℝ≥0∞))
  change (∀ n : ℕ, 4 ≤ n →
    (2 / 25 + 1 / 2 : ℝ) * Real.exp (-(1 / 10 : ℝ)) ≤ F n) ∧
      (∀ n : ℕ, L n = 0)
  exact ⟨(fun n hn => by simpa only [T] using hCash n hn), hLedger⟩
