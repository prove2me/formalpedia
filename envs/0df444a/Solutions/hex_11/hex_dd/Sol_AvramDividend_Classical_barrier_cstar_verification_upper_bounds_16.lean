-- Prove2me | solution 16 for AvramDividend.Classical.barrier_cstar_verification_upper_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T09:06:57.997067+00:00
-- url     : https://prove2.me/submissions/551b0b5d-6c33-4b8a-a3b2-7fcdad8aa4c2

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_40.hex_dc.Thm_AvramDividend_Classical_vcstar_capped_upper_bound_all_capital
import Theorems.hex_f3.hex_18.Thm_AvramDividend_Classical_local_verification
import Theorems.hex_df.hex_b7.Thm_AvramDividend_Classical_avram_sweep19_vcstar_top_original_verification_hypotheses

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨
      ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    (∀ x : ℝ, 0 ≤ x →
      valueFunctionLe X q (cstar W) x ≤ ENNReal.ofReal (vcstar W x)) ∧
    ((∀ y : ℝ, (cstar W).toReal < y →
      X.GeneratorIntegrable (vcstar W) y ∧
        X.generator (vcstar W) y - q * vcstar W y ≤ 0) →
      ∀ x : ℝ, 0 ≤ x →
        valueFunction X q x ≤ ENNReal.ofReal (vcstar W x)) := by
  constructor
  · exact vcstar_capped_upper_bound_all_capital X hX q hq W hW hc h_smooth
  · intro hgen
    obtain ⟨hcont, hnonneg, hneg, hsmooth, hhjb⟩ :=
      avram_sweep19_vcstar_top_original_verification_hypotheses
        X hX q hq W hW hc h_smooth hgen
    have htop : (0 : ℝ≥0∞) < ⊤ := by simp
    exact (local_verification
      X hX q hq (vcstar W) ⊤ htop
      hcont hnonneg hneg hsmooth hhjb).2 rfl
