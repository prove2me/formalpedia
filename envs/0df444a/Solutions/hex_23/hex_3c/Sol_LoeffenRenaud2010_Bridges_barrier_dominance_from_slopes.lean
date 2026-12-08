-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_dominance_from_slopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:28:53.477812+00:00
-- url     : https://prove2.me/submissions/bdc99681-c74c-45b4-9fc9-03b7967b9644

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
set_option autoImplicit false

theorem solution (d W : ℝ → ℝ) (b x a : ℝ)
    (hb : 0 ≤ b) (hbx : b < x) (ha : 0 ≤ a)
    (hW : Monotone W) (hWb : 0 ≤ W b)
    (hneg : ∀ y < 0, d y = 0)
    (hbelow : ∀ y ∈ Icc 0 b, d y = a * W y)
    (hc : ContinuousOn d (Icc b x))
    (hsl : ∀ y ∈ Ioo b x, ∃ s : ℝ, 0 ≤ s ∧ HasDerivAt d s y) :
    0 ≤ d x ∧ ∀ y ≤ x, d y ≤ d x := by
  have hm : MonotoneOn d (Icc b x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b x) hc ?_ ?_
    · rw [interior_Icc]
      intro y hy
      obtain ⟨s, _, hs⟩ := hsl y hy
      exact hs.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      obtain ⟨s, hs0, hs⟩ := hsl y hy
      rwa [hs.deriv]
  have hbmem : b ∈ Icc b x := ⟨le_rfl, hbx.le⟩
  have hxmem : x ∈ Icc b x := ⟨hbx.le, le_rfl⟩
  have hdb : 0 ≤ d b := by
    rw [hbelow b ⟨hb, le_rfl⟩]
    exact mul_nonneg ha hWb
  have hdbx : d b ≤ d x := hm hbmem hxmem hbx.le
  have hdx : 0 ≤ d x := hdb.trans hdbx
  refine ⟨hdx, fun y hy => ?_⟩
  by_cases hy0 : y < 0
  · rwa [hneg y hy0]
  by_cases hyb : y ≤ b
  · have hs : d y ≤ d b := by
      rw [hbelow y ⟨le_of_not_gt hy0, hyb⟩, hbelow b ⟨hb, le_rfl⟩]
      exact mul_le_mul_of_nonneg_left (hW hyb) ha
    exact hs.trans hdbx
  · exact hm ⟨le_of_not_ge hyb, hy⟩ hxmem hy
