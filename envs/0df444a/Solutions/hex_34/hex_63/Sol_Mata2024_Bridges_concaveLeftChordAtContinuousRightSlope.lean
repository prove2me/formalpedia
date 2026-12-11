-- Prove2me | solution 1 for Mata2024.Bridges.concaveLeftChordAtContinuousRightSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:21.430974+00:00
-- url     : https://prove2.me/submissions/0f5a44b0-d44f-418e-9df4-5d5e92b9c289

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (w : ℝ→ℝ) (C : ℝ) (hC : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x))
    (x : ℝ) (hx : 0<x) (hS : ContinuousAt (fun y => rightSlope w (max 0 y)) x) :
    Tendsto (fun ε : ℝ => (w x-w (x-ε))/ε) (𝓝[>]0) (𝓝 (rightSlope w x)) ∧
      leftSlope w x=rightSlope w x := by
  obtain ⟨_,_,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hC hB
  have hp : ∀ᶠ ε : ℝ in 𝓝[>]0, 0<ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>]0, ε<x := nhdsWithin_le_nhds (Iio_mem_nhds hx)
  have he : ∀ᶠ ε : ℝ in 𝓝[>]0,
      rightSlope w x≤(w x-w (x-ε))/ε ∧
      (w x-w (x-ε))/ε≤rightSlope w (max 0 (x-ε)) := by
    filter_upwards [hp,hsmall] with ε he ht
    have H := hChord (x-ε) (sub_nonneg.mpr ht.le) x (sub_lt_self _ he)
    rwa [sub_sub_cancel,max_eq_right (sub_nonneg.mpr ht.le)] at *
  have hT : Tendsto (fun ε : ℝ => rightSlope w (max 0 (x-ε)))
      (𝓝[>]0) (𝓝 (rightSlope w x)) := by
    have h₀ : Tendsto (fun ε : ℝ => x-ε) (𝓝[>]0) (𝓝 x) := by
      have H : Continuous (fun ε : ℝ => x-ε) := continuous_const.sub continuous_id
      simpa only [sub_zero] using (H.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def,max_eq_right hx.le] using hS.tendsto.comp h₀
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (he.mono (fun _ H => H.1)) (he.mono (fun _ H => H.2))
  exact ⟨h,h.limUnder_eq⟩
