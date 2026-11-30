-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_eligible_initial_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:26.615555+00:00
-- url     : https://prove2.me/submissions/f93ed5de-26e1-41ce-b7b0-73586ffd7ce2

import Mathlib
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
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
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (H : ℝ≥0) :
    (((dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ))) {0}).toReal =
      rightLimit D 0 ω := by 
  have h0 : (0 : ℝ) ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ) :=
    ⟨⟨le_rfl,Or.inl rfl⟩,H.2⟩
  rw [Measure.restrict_apply (measurableSet_singleton _),Set.singleton_inter_of_mem h0]
  have h := dividendMeasure_singleton_eq_rightLimit_sub D hD ω 0
  rw [NNReal.coe_zero,hD.1 ω,sub_zero] at h
  rw [h,ENNReal.toReal_ofReal]
  have hle := dividendStrategy_le_rightLimit D hD ω 0
  simpa only [hD.1 ω] using hle
