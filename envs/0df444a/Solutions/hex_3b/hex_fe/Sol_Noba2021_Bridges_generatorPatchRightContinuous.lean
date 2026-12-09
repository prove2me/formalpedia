-- Prove2me | solution 1 for Noba2021.Bridges.generatorPatchRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:13:19.216744+00:00
-- url     : https://prove2.me/submissions/d3cdccf9-4dff-4376-adad-b12d0dbfe179

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hg : ContinuousOn g (Ici a))
    (hInterior : ∀ x∈Ioo 0 a,g x=0) :
    let G (x : ℝ) := if a ≤ x then g x else 0
    Measurable G ∧ (∀ x>0,G x=g x) ∧
      (∀ x ≥ 0, ContinuousWithinAt G (Ici x) x) ∧
      ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |G x|≤C := by
  let G (x : ℝ) := if a ≤ x then g x else 0
  have hM : Measurable G := hg.measurable_piecewise continuousOn_const isClosed_Ici.measurableSet
  have hE (x : ℝ) (hx : 0<x) : G x=g x := by
    by_cases h : a≤x
    · exact if_pos h
    · exact (if_neg h).trans (hInterior x ⟨hx,lt_of_not_ge h⟩).symm
  have hR (x : ℝ) (_ : 0≤x) : ContinuousWithinAt G (Ici x) x := by
    by_cases h : a≤x
    · have hC := (hg x h).mono (Ici_subset_Ici.mpr h)
      have hG : G =ᶠ[𝓝[Ici x] x] g := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact if_pos (h.trans ht)
      rw [ContinuousWithinAt,show G x=g x from if_pos h]
      exact hC.tendsto.congr' hG.symm
    · have hG : G =ᶠ[𝓝[Ici x] x] (fun _ => 0) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with t ht
        exact if_neg (not_le_of_gt ht)
      rw [ContinuousWithinAt,show G x=0 from if_neg h]
      exact tendsto_const_nhds.congr' hG.symm
  refine ⟨hM,hE,hR,?_⟩
  intro B hB
  have hK : IsCompact (g '' Icc a (max a B)) :=
    isCompact_Icc.image_of_continuousOn (hg.mono (show Icc a (max a B) ⊆ Ici a from fun _ hx => hx.1))
  obtain ⟨C,hC⟩ := hK.isBounded.subset_ball (0:ℝ)
  refine ⟨max C 0,le_max_right ..,fun x hx => ?_⟩
  by_cases h : a≤x
  · have hh := hC (show g x∈g '' Icc a (max a B) from ⟨x,⟨h,hx.2.trans (le_max_right ..)⟩,rfl⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
    exact (show |G x| ≤ max C 0 by rw [show G x=g x from if_pos h]; exact hh.le.trans (le_max_left ..))
  · change |if a≤x then g x else 0| ≤ max C 0
    simp [h]
