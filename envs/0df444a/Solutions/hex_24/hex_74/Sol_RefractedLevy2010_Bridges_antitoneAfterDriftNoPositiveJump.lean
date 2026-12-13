-- Prove2me | solution 1 for RefractedLevy2010.Bridges.antitoneAfterDriftNoPositiveJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:04.26017+00:00
-- url     : https://prove2.me/submissions/f76c38bc-2ca1-4478-bc96-2201e4828fb1

import Mathlib

open Set Filter
open scoped NNReal Topology

theorem solution (f : ℝ≥0 → ℝ) (d : ℝ)
    (h : Antitone (fun s => f s-d*(s:ℝ))) :
    ∀ t l,0<t → Tendsto f (𝓝[<] t) (𝓝 l) → f t ≤ l := by
  intro t l ht hl
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hc : Continuous (fun s : ℝ≥0 => d*(s:ℝ)) := continuous_const.mul continuous_subtype_val
  have htL : Tendsto (fun s => f s-d*(s:ℝ)) (𝓝[<] t) (𝓝 (l-d*(t:ℝ))) :=
    hl.sub hc.continuousWithinAt.tendsto
  have hE : ∀ᶠ s in 𝓝[<] t, f t-d*(t:ℝ)≤f s-d*(s:ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Iio t) (a := t)] with s hs
    exact h (mem_Iio.mp hs).le
  linarith [ge_of_tendsto htL hE]
