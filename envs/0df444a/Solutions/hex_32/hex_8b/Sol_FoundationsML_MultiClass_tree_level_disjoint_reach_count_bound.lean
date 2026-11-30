-- Prove2me | solution 1 for FoundationsML.MultiClass.tree_level_disjoint_reach_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:49.850172+00:00
-- url     : https://prove2.me/submissions/6535cb30-5ef8-4f95-810a-6f8163185131

import Mathlib

open Finset

theorem solution {𝒵 ι : Type*} (m : ℕ) (z : Fin m → 𝒵) (V : Finset ι) (depth : ι → ℕ)
    (reach : ι → Set 𝒵) (L : ℕ) (hdepth : ∀ v ∈ V, depth v < L)
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → depth v = depth w → Disjoint (reach v) (reach w)) :
    ∑ v ∈ V, ∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (z i) ≤ m * L := by
  classical
  rw [sum_comm]
  have hpt : ∀ i, ∑ v ∈ V, (reach v).indicator (fun _ => (1 : ℝ)) (z i) ≤ L := by
    intro i
    rw [← sum_fiberwise_of_maps_to (s := V) (t := range L) (g := depth)
      (fun v hv => mem_range.2 (hdepth v hv))]
    calc ∑ d ∈ range L, ∑ v ∈ V with depth v = d, (reach v).indicator (fun _ => (1 : ℝ)) (z i)
        ≤ ∑ _d ∈ range L, (1 : ℝ) := by
          refine sum_le_sum fun d _ => ?_
          rw [← sum_filter_add_sum_filter_not (V.filter fun v => depth v = d) (fun v => z i ∈ reach v)]
          have h0 : ∑ v ∈ (V.filter fun v => depth v = d).filter (fun v => ¬ z i ∈ reach v),
              (reach v).indicator (fun _ => (1 : ℝ)) (z i) = 0 :=
            sum_eq_zero fun v hv => Set.indicator_of_notMem (mem_filter.1 hv).2 _
          have h1 : ∑ v ∈ (V.filter fun v => depth v = d).filter (fun v => z i ∈ reach v),
              (reach v).indicator (fun _ => (1 : ℝ)) (z i) =
              (((V.filter fun v => depth v = d).filter (fun v => z i ∈ reach v)).card : ℝ) := by
            rw [card_eq_sum_ones, Nat.cast_sum]
            exact sum_congr rfl fun v hv => by
              rw [Set.indicator_of_mem (mem_filter.1 hv).2]; simp
          have hc : ((V.filter fun v => depth v = d).filter (fun v => z i ∈ reach v)).card ≤ 1 := by
            rw [card_le_one]
            intro a ha b hb
            simp only [mem_filter] at ha hb
            by_contra hab
            exact Set.disjoint_left.1 (hdisj a ha.1.1 b hb.1.1 hab (ha.1.2.trans hb.1.2.symm))
              ha.2 hb.2
          rw [h0, h1, add_zero]; exact_mod_cast hc
      _ = L := by simp
  calc ∑ i, ∑ v ∈ V, (reach v).indicator (fun _ => (1 : ℝ)) (z i) ≤ ∑ _i : Fin m, (L : ℝ) :=
        sum_le_sum fun i _ => hpt i
    _ = m * L := by simp
