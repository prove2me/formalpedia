-- Prove2me | solution 1 for RefractedLevy2010.Bridges.uniformLimitNoPositiveJumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:41.278686+00:00
-- url     : https://prove2.me/submissions/c04f7ca6-0921-4c71-ae84-b7d15eb96ecf

import Mathlib

open Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (F : ℕ → ℝ≥0 → ℝ) (G : ℝ≥0 → ℝ)
    (hF : ∀ n t l,0<t → Tendsto (F n) (𝓝[<] t) (𝓝 l) → F n t ≤ l)
    (hLeft : ∀ n t,0<t → ∃ l,Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hU : ∀ T : ℝ≥0,TendstoUniformlyOn F G atTop (Iic T)) :
    ∀ t l,0<t → Tendsto G (𝓝[<] t) (𝓝 l) → G t ≤ l := by
  intro t l ht hl
  by_contra! h
  let e := (G t-l)/3
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hU t) e he).exists
  obtain ⟨L,hL⟩ := hLeft n t ht
  have hG := hn t (by simp)
  have hgt : G t-e < F n t := by
    rw [Real.dist_eq,abs_lt] at hG
    linarith [hG.2,hG.1]
  have hS : ∀ᶠ s in 𝓝[<] t,F n s ≤ G s+e := by
    filter_upwards [eventually_mem_nhdsWithin (a:=t) (s:=Iio t)] with s hs
    have H := hn s (mem_Iic.mpr (mem_Iio.mp hs).le)
    rw [Real.dist_eq,abs_lt] at H
    linarith [H.2,H.1]
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hLe : L ≤ l+e := le_of_tendsto_of_tendsto hL (hl.add tendsto_const_nhds) hS
  have H₀ := hF n t L ht hL
  dsimp [e] at hgt hLe
  linarith
