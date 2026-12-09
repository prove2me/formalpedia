-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.bandBoundFromLeftMask
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:51:05.648133+00:00
-- url     : https://prove2.me/submissions/dfa8f15c-f90d-49ba-a13c-7140ca012fe4

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (U : ℝ → ℝ) (S : Set ℝ) (C : ℝ)
    (hS : ∀ s ∈ S, U s ≤ C)
    (hleft : ∀ t > 0, ∃ l ≥ U t, Tendsto U (𝓝[<] t) (𝓝 l)) :
    ∀ t > 0, (∀ s<t, s ∈ S) → U t ≤ C := by
  intro t ht hs
  obtain ⟨l,hUl,hl⟩ := hleft t ht
  have hQ : ∀ᶠ s in 𝓝[<] t, U s ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with s hst
    exact hS s (hs s hst)
  exact hUl.trans (le_of_tendsto hl hQ)
