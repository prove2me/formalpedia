-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.continuous_time_sections_and_uniform_space_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:51:54.289548+00:00
-- url     : https://prove2.me/submissions/4bd9fd44-f561-41e8-95e0-77b7f7a20c3f

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F D : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (T : ℝ)
    (hp : ContinuousOn p (Icc 0 T)) (hPos : ∀ t ∈ Icc 0 T, 0 < p t)
    (hTime : ∀ q > 0, ContinuousOn (fun s => F s q) (Icc 0 T))
    (hDer : ∀ s ∈ Icc 0 T, ∀ q > 0, HasDerivAt (F s) (D s q) q)
    (hBound : ∀ d > (0 : ℝ), ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ q ≥ d, ‖D s q‖ ≤ K) :
    ContinuousOn (fun s => F s (p s)) (Icc 0 T) := by
  intro t ht
  let d := p t / 2
  have hd : 0 < d := half_pos (hPos _ ht)
  have hpt : d < p t := half_lt_self (hPos _ ht)
  obtain ⟨K,hK,hB⟩ := hBound d hd
  have hVar : Tendsto (fun s => F s (p s) - F s (p t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have H := (Metric.tendsto_nhds.mp (hp t ht).tendsto (ε/(K+1)) (div_pos hε (by positivity)))
    have hR := ((hp t ht).tendsto.eventually (Ioi_mem_nhds hpt))
    have hIn : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Icc 0 T := self_mem_nhdsWithin
    filter_upwards [H,hR,hIn] with s hS hR hI
    rw [dist_zero_right]
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hDer s hI z (hd.trans_le hz)).differentiableAt)
      (fun z hz => by rw [(hDer s hI z (hd.trans_le hz)).deriv]; exact hB s hI z hz)
      (convex_Ici d) hpt.le hR.le
    have hS' : ‖p s-p t‖ < ε/(K+1) := by rwa [dist_eq_norm] at hS
    have H' := (lt_div_iff₀ (show 0<K+1 by positivity)).mp hS'
    exact hLip.trans_lt (by linarith [norm_nonneg (p s-p t)])
  have h := hVar.add ((hTime (p t) (hPos _ ht)) t ht).tendsto
  show Tendsto (fun s => F s (p s)) (𝓝[Icc 0 T] t) (𝓝 (F t (p t)))
  simpa only [sub_add_cancel,zero_add] using h
