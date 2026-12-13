-- Prove2me | solution 1 for KLP2012.Bridges.cadlagCompactUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:25.922433+00:00
-- url     : https://prove2.me/submissions/06fe9f8a-ef9b-4bd0-8817-7c7825de6582

import Mathlib
open Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ)
    (hR : ∀ t,ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t>0,∃ y,Tendsto f (𝓝[<] t) (𝓝 y))
    (T : ℝ≥0) : ∃ M : ℝ, ∀ t ≤ T,f t ≤ M := by
  classical
  have localBound (t : ℝ≥0) : ∃ M : ℝ,{s | f s ≤ M}∈𝓝 t := by
    by_cases H : t=0
    · subst t
      refine ⟨f 0+1,?_⟩
      have h := hR 0 (Iic_mem_nhds (lt_add_one (f 0)))
      rwa [Ici_zero_eq_univ,nhdsWithin_univ] at h
    · obtain ⟨v,hv⟩ := hL t (pos_of_ne_zero H)
      let M := max (v+1) (f t+1)
      have hL' : {s | f s ≤ M} ∈ 𝓝[<] t :=
        hv (Iic_mem_nhds ((lt_add_one v).trans_le (le_max_left _ _)))
      have hR' : {s | f s ≤ M} ∈ 𝓝[≥] t :=
        hR t (Iic_mem_nhds ((lt_add_one (f t)).trans_le (le_max_right _ _)))
      exact ⟨M,by rw [←nhdsLT_sup_nhdsGE]; exact ⟨hL',hR'⟩⟩
  choose M hM using localBound
  obtain ⟨i,hi,hcover⟩ := isCompact_Icc.elim_nhds_subcover
      (s:=Icc (0:ℝ≥0) T) (fun t=>{s | f s ≤ M t}) (fun t _=>hM t)
  obtain ⟨B,hB⟩ := ((i.finite_toSet).image M).bddAbove
  refine ⟨B,?_⟩
  intro t ht
  obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp (hcover (show t∈Icc (0:ℝ≥0) T from ⟨by simp,ht⟩))
  exact hxs.trans (hB (mem_image_of_mem M hs))
