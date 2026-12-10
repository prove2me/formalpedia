-- Prove2me | solution 1 for FastRatesSVM.GeomNoise.theorem_2_6_q_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:28:10.423526+00:00
-- url     : https://prove2.me/submissions/1ead4f67-bef0-476a-affb-33806c6a532c

import Mathlib
import Definitions.hex_ed.hex_4a.Def_FastRatesSVM_GeomNoise_Tau
import Definitions.hex_75.hex_1f.Def_FastRatesSVM_GeomNoise_TsybakovNoise
import Definitions.hex_d8.hex_f7.Def_FastRatesSVM_GeomNoise_GeometricNoise
import Definitions.hex_30.hex_ae.Def_FastRatesSVM_GeomNoise_Envelope
import Theorems.hex_a1.hex_35.Thm_FastRatesSVM_GeomNoise_theorem_2_6
open MeasureTheory
theorem solution {d : ℕ} (hd : 0 < d) (X : Set (EuclideanSpace ℝ (Fin d))) (hX : IsCompact X)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη : Measurable η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (γ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (henv : FastRatesSVM.GeomNoise.HasEnvelope X μ η γ)
    (hts : FastRatesSVM.GeomNoise.HasTsybakovNoiseExponent X μ η (ENNReal.ofReal q)) :
    ∀ α : ℝ, 0 < α → α < (q + 1) * γ / d →
      FastRatesSVM.GeomNoise.HasGeometricNoiseExponent X μ η α :=
  (FastRatesSVM.GeomNoise.theorem_2_6 hd X hX μ hμX η hη hη01 γ q hq0 henv hts).2 hq1
