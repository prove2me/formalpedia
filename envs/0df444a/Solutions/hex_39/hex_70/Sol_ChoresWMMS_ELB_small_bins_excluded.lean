-- Prove2me | solution 1 for ChoresWMMS.ELB.small_bins_excluded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:19:43.284574+00:00
-- url     : https://prove2.me/submissions/cdce0906-1bf5-43d1-a54b-1e5667a0d156

import Mathlib

open Finset

theorem solution {H B : Type} [Fintype H] [Fintype B] [DecidableEq B]
    (σ : H → B) (z : H → ℝ) (cap : B → ℝ) (S : Finset H) (L : Finset B) (η : ℝ)
    (hz : ∀ h, 0 ≤ z h)
    (hpack : ∀ b, ∑ h ∈ univ.filter (fun h => σ h = b), z h ≤ cap b)
    (hη : ∀ h ∈ S, η ≤ z h) (hL : ∀ b ∈ L, cap b < η) :
    ∑ h ∈ S, z h ≤ ∑ b ∈ univ \ L, cap b := by
  have hbin : ∀ h ∈ S, σ h ∉ L := by
    intro h hh hmem
    have hle : z h ≤ ∑ h' ∈ univ.filter (fun h' => σ h' = σ h), z h' :=
      single_le_sum (f := z) (fun i _ => hz i) (by simp)
    have := hpack (σ h)
    have := hL _ hmem
    have := hη h hh
    linarith
  calc ∑ h ∈ S, z h
      ≤ ∑ h ∈ univ.filter (fun h => σ h ∈ univ \ L), z h := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro h hh; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; exact hbin h hh
        · intro i _ _; exact hz i
    _ = ∑ b ∈ univ \ L, ∑ h ∈ univ.filter (fun h => σ h = b), z h := by
        rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun h => σ h ∈ univ \ L))
          (t := univ \ L) (g := σ)
          (fun h hh => by simp only [mem_filter, mem_univ, true_and] at hh; exact hh)]
        refine sum_congr rfl (fun b hb => ?_)
        congr 1
        ext h
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun hh => hh.2
        · intro hh; exact ⟨hh ▸ hb, hh⟩
    _ ≤ ∑ b ∈ univ \ L, cap b := sum_le_sum (fun b _ => hpack b)
