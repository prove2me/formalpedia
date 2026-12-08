-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_c1_compact_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:58.184904+00:00
-- url     : https://prove2.me/submissions/c4f10450-79d0-4688-aabd-c3ba9a5ad839

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (a b : ℝ) (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u-f v| ≤ C*|u-v| := by
  have hs : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hD (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ f t :=
    ((hC.differentiableOn (by norm_num)) t (hs ht)).differentiableAt (Ioi_mem_nhds (hs ht))
  have hc : ContinuousOn (fun t => |deriv f t|) (Icc a b) :=
    ((hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).abs).mono hs
  obtain ⟨C,hC'⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 C,le_max_left _ _,fun u hu v hv => ?_⟩
  have H (t : ℝ) (ht : t ∈ Icc a b) : ‖deriv f t‖ ≤ max 0 C := by
    rw [Real.norm_eq_abs]
    exact (hC' ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hD H (convex_Icc a b) hv hu
