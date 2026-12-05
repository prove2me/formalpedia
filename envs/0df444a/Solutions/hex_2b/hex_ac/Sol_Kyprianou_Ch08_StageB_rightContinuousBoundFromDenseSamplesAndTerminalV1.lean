-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rightContinuousBoundFromDenseSamplesAndTerminalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:19.114815+00:00
-- url     : https://prove2.me/submissions/ec492395-0ce1-4ec6-976f-a3167519883b

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter Topology
open scoped NNReal
set_option autoImplicit false

theorem solution (T : ℝ≥0) (d : ℕ → {t : ℝ≥0 // t ≤ T}) (hd : DenseRange d)
    (f : ℝ≥0 → ℝ) (hf : ∀ s, ContinuousWithinAt f (Ici s) s) (y : ℝ)
    (hs : ∀ n, f (d n).1 ≤ y) (hT : f T ≤ y) :
    ∀ t : ℝ≥0, t ≤ T → f t ≤ y := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hT
  · by_contra! hbad
    have hN : {u | y < f u} ∈ 𝓝[>] t :=
      ((hf t).mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hbad)
    obtain ⟨r, hr, hrS⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hlt).1 hN
    have hO : IsOpen (((↑) : {u : ℝ≥0 // u ≤ T} → ℝ≥0) ⁻¹' Ioo t r) :=
      isOpen_Ioo.preimage continuous_subtype_val
    have hNE : (((↑) : {u : ℝ≥0 // u ≤ T} → ℝ≥0) ⁻¹' Ioo t r).Nonempty := by
      obtain ⟨u, hu₁, hu₂⟩ := exists_between hr.1
      exact ⟨⟨u, hu₂.le.trans hr.2⟩, hu₁, hu₂⟩
    obtain ⟨k, hk⟩ := hd.exists_mem_open hO hNE
    exact (not_lt_of_ge (hs k)) (hrS hk)
