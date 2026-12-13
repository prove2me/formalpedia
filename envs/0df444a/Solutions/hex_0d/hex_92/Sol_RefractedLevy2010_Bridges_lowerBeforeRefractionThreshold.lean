-- Prove2me | solution 1 for RefractedLevy2010.Bridges.lowerBeforeRefractionThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:38.511416+00:00
-- url     : https://prove2.me/submissions/26bcd8ba-34cd-4ccb-805e-dbdc37e88305

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_02.hex_46.Thm_RefractedLevy2010_Bridges_refractedBeforeThreshold
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal

private theorem lower_lt_iff {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (s : ℝ≥0∞) :
    lower U c ω < s ↔ ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < s ∧ U t ω < c := by
  simp only [lower, iInf_lt_iff]
  exact ⟨fun ⟨t,h,ht⟩ => ⟨t,h.1,ht,h.2⟩, fun ⟨t,h,ht,h'⟩ => ⟨t,⟨h,h'⟩,ht⟩⟩

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x c : ℝ) (hδ : 0 ≤ δ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, (lower U c ω < upper U b ω ↔
      lower (baseProcess X x) c ω < upper (baseProcess X x) b ω) := by
  filter_upwards [RefractedLevy2010.Bridges.refractedBeforeThreshold X δ b x U hU,
    RefractedLevy2010.Bridges.upperAtRefractionThreshold X δ b x hδ U hU] with ω hpre hup
  rw [← hup,lower_lt_iff,lower_lt_iff]
  constructor
  · rintro ⟨t,ht,hs,hl⟩
    refine ⟨t,ht,hs,?_⟩
    simpa [hpre t hs.le,baseProcess] using hl
  · rintro ⟨t,ht,hs,hl⟩
    refine ⟨t,ht,hs,?_⟩
    simpa [hpre t hs.le,baseProcess] using hl
