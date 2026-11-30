-- Prove2me | solution 1 for Arxiv2507_18491.small_leaf_boxes_not_adjacent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:21:09.992204+00:00
-- url     : https://prove2.me/submissions/174fbd1c-d056-4fcc-81c7-75a28f0d8ae4

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology
open Arxiv2507_18491
theorem solution (T S : Set (ℝ × ℝ × ℝ)) (dgap : ℝ)
    (hgap : ∀ p ∈ T, ∀ q ∈ S, dgap ≤ |p.2.2 - q.2.2|) (ct cs : ℝ × ℝ × ℝ) (ht hs : ℝ)
    (ht0 : 0 < ht) (hs0 : 0 < hs) (hht : ht < dgap / 2) (hhs : hs < dgap / 2)
    (hT : ∃ p ∈ T, p ∈ box ct ht) (hS : ∃ q ∈ S, q ∈ box cs hs) :
    Disjoint (box ct ht) (box cs hs) := by
  obtain ⟨p, hpT, hp⟩ := hT
  obtain ⟨q, hqS, hq⟩ := hS
  have hg := hgap p hpT q hqS
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [box, Set.mem_setOf_eq] at hp hq hx1 hx2
  obtain ⟨-, -, a1⟩ := hp
  obtain ⟨-, -, a2⟩ := hq
  obtain ⟨-, -, a3⟩ := hx1
  obtain ⟨-, -, a4⟩ := hx2
  rw [abs_le] at a1 a2 a3 a4
  have : |p.2.2 - q.2.2| < dgap := by rw [abs_lt]; constructor <;> linarith
  linarith


