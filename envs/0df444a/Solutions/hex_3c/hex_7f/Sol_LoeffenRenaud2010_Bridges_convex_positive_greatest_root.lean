-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.convex_positive_greatest_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:55:20.215925+00:00
-- url     : https://prove2.me/submissions/4f8d9bc2-b9d5-4110-a13b-9c15ce7defaa

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hzero : ψ 0 = 0) (hcont : ContinuousWithinAt ψ (Ici 0) 0)
    (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hhi : ∃ t : ℝ, 0 ≤ t ∧ q < ψ t) :
    ∃ φ : ℝ, 0 < φ ∧ IsGreatest {r : ℝ | 0 ≤ r ∧ ψ r = q} φ := by
  obtain ⟨t, ht, hqt⟩ := hhi
  have hc : ContinuousOn ψ (Ici 0) := by
    intro x hx
    by_cases hz : x = 0
    · simpa only [hz] using hcont
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
      have hd : ContinuousOn ψ (Ioi 0) := by
        simpa [interior_Ici] using hconv.continuousOn_interior
      exact ((hd x hp).continuousAt (Ioi_mem_nhds hp)).continuousWithinAt
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ h => h.1
  obtain ⟨φ, hφ, hφq⟩ := intermediate_value_Icc ht (hc.mono hsub)
    (show q ∈ Icc (ψ 0) (ψ t) from ⟨hzero.trans_le hq.le, hqt.le⟩)
  have hp : 0 < φ := by
    by_contra! h
    have H : φ = 0 := le_antisymm h hφ.1
    rw [H, hzero] at hφq
    linarith
  refine ⟨φ, hp, ⟨hp.le, hφq⟩, ?_⟩
  intro r hr
  by_contra! hlt
  have hr0 : 0 < r := hp.trans hlt
  have hrq : ψ r = q := hr.2
  have hratio : φ / r < 1 := (div_lt_one hr0).2 hlt
  have H := hconv.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show r ∈ Ici 0 from hr.1)
    (show 0 ≤ 1 - φ / r from sub_nonneg.mpr hratio.le)
    (show 0 ≤ φ / r from div_nonneg hp.le hr0.le)
    (show 1 - φ / r + φ / r = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hzero, hrq] at H
  rw [div_mul_cancel₀ _ hr0.ne', hφq] at H
  exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hratio hq)) H
