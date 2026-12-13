-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedBeforeThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:14.381703+00:00
-- url     : https://prove2.me/submissions/c6706207-0847-498d-8e7e-e4a79984dfe5

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U b ω →
      U t ω = x + X.X t ω := by
  filter_upwards [hU.2.2] with ω he
  intro t ht
  let f : ℝ → ℝ := fun s => if b < U s.toNNReal ω then 1 else 0
  have hi (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (t : ℝ)) : f s = 0 := by
    have hpos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hst : s.toNNReal < t := by
      exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by
        simpa [Real.coe_toNNReal s hs.1.le] using hs.2)
    have hnot : ¬ b < U s.toNNReal ω := by
      intro hh
      have hclock : upper U b ω ≤ (s.toNNReal : ℝ≥0∞) :=
        (iInf_le _ s.toNNReal).trans (iInf_le _ ⟨hpos,hh⟩)
      exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hst)) (ht.trans hclock)
    simp [f,hnot]
  have hzero : (∫ s in (0 : ℝ)..(t : ℝ), f s) = 0 := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo hi,integral_zero]
  change U t ω = _
  rw [he t]
  change x + X.X t ω - δ * (∫ s in (0 : ℝ)..(t : ℝ), f s) = _
  rw [hzero,mul_zero,sub_zero]
