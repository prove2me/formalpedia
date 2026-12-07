-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:51:10.791492+00:00
-- url     : https://prove2.me/submissions/3689a0b4-7d45-47ca-bdb6-3bb2fc6eedf9

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x a : Time) (hxa : x ≤ a)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hNull : Y.law x {w | ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧
      (∀ s ≥ τ, Y.process s w = ⊤)} = 0) :
    ∀ᵐ w ∂Y.law x, ∀ τ : Time, upcross Y a w = (τ : Mass) →
      Y.process τ w < ⊤ := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  have hStart : ∀ᵐ w ∂Y.law x, Y.process 0 w = (x : Mass) :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (Y.measurable_coordinate 0) measurable_const)).mpr (Y.starts_at x)
  have he : ∀ᵐ w ∂Y.law x, ¬ ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧ (∀ s ≥ τ, Y.process s w = ⊤) := by
    rw [ae_iff]
    simpa only [not_not] using hNull
  filter_upwards [hAbs x,hStart,he] with w hAbsW h0 hn
  intro τ hτ
  by_contra! h
  have hTop : Y.process τ w = ⊤ := top_unique h
  have hpos : 0 < τ := by
    by_contra! hle
    have hz : τ = 0 := le_antisymm hle zero_le
    exact ENNReal.coe_ne_top (h0.symm.trans (hz ▸ hTop))
  apply hn
  refine ⟨τ,hpos,?_,fun s hs => (hAbsW τ s hs).2 hTop⟩
  intro s hs
  by_contra! hHigh
  have hspos : 0 < s := by
    by_contra! hle
    have hz : s = 0 := le_antisymm hle zero_le
    have hStartLe : (x : Mass) ≤ (a : Mass) := ENNReal.coe_le_coe.mpr hxa
    exact hHigh.not_ge (by simpa only [hz,h0] using hStartLe)
  have hMin : upcross Y a w ≤ (s : Mass) :=
    sInf_le ⟨ENNReal.coe_ne_top, ENNReal.coe_pos.mpr hspos,
      by simpa only [ENNReal.toNNReal_coe] using hHigh⟩
  rw [hτ] at hMin
  exact hs.not_ge (ENNReal.coe_le_coe.mp hMin)

