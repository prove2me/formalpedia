-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_eligible_cell_set
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:13:38.298166+00:00
-- url     : https://prove2.me/submissions/003452ed-7c77-4d4d-be9d-6ad0cc407ed9

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (a b θ : ℝ≥0) (hab : a < b) (hbθ : b ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    Ioc (a : ℝ) (b : ℝ) ∩ (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) =
      if (b : ℝ≥0∞) < ruinTime X x D ω then Ioc (a : ℝ) (b : ℝ)
      else Ioo (a : ℝ) (b : ℝ) := by 
  classical
  by_cases he : (b : ℝ≥0∞) < ruinTime X x D ω
  · rw [if_pos he]
    ext t
    constructor
    · exact fun h => h.1
    · intro ht
      have ht0 : 0 ≤ t := a.2.trans ht.1.le
      have hc : ENNReal.ofReal t ≤ (b : ℝ≥0∞) := by
        rw [← (show ENNReal.ofReal (b : ℝ) = (b : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)]
        exact ENNReal.ofReal_le_ofReal ht.2
      exact ⟨ht, ⟨ht0, Or.inr (hc.trans_lt he)⟩, ht.2.trans (NNReal.coe_le_coe.mpr hbθ)⟩
  · rw [if_neg he]
    have hbR : (b : ℝ≥0∞) = ruinTime X x D ω :=
      le_antisymm ((by exact_mod_cast hbθ : (b : ℝ≥0∞) ≤ (θ : ℝ≥0∞)).trans hθ) (le_of_not_gt he)
    ext t
    constructor
    · intro ht
      refine ⟨ht.1.1, lt_of_le_of_ne ht.1.2 ?_⟩
      intro htb
      have hpos : 0 < t := lt_of_le_of_lt a.2 ht.1.1
      rcases ht.2.1.2 with h | h
      · exact (ne_of_gt hpos) h
      · rw [htb, ENNReal.ofReal_coe_nnreal, hbR] at h
        exact (lt_irrefl _) h
    · intro ht
      have ht0 : 0 ≤ t := a.2.trans ht.1.le
      have hlt : ENNReal.ofReal t < (b : ℝ≥0∞) := by
        rw [← (show ENNReal.ofReal (b : ℝ) = (b : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr ht.2
      exact ⟨⟨ht.1, ht.2.le⟩, ⟨ht0, Or.inr (hlt.trans_le hbR.le)⟩,
        ht.2.le.trans (NNReal.coe_le_coe.mpr hbθ)⟩
