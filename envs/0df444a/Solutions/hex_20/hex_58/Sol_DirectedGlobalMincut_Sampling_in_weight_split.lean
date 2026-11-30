-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.in_weight_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:22.231058+00:00
-- url     : https://prove2.me/submissions/25fca462-9263-419a-a877-60ab77a7d1d7

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (h : Fin m → ℝ) (S : Finset (Fin n)) :
    ∑ a ∈ G.arcs.filter (fun a => G.head a ∈ S), h a =
      ∑ a ∈ G.enteringArcs S, h a + ∑ a ∈ G.arcs.filter (fun a => G.tail a ∈ S ∧ G.head a ∈ S), h a ∧
    (((S.card : ℝ) ≤ ∑ a ∈ G.arcs.filter (fun a => G.head a ∈ S), h a) →
      ∑ a ∈ G.arcs.filter (fun a => G.tail a ∈ S ∧ G.head a ∈ S), h a ≤ (S.card : ℝ) - 1 →
      1 ≤ ∑ a ∈ G.enteringArcs S, h a) := by
  have key : ∑ a ∈ G.arcs.filter (fun a => G.head a ∈ S), h a =
      ∑ a ∈ G.enteringArcs S, h a + ∑ a ∈ G.arcs.filter (fun a => G.tail a ∈ S ∧ G.head a ∈ S), h a := by
    rw [← Finset.sum_filter_add_sum_filter_not (G.arcs.filter (fun a => G.head a ∈ S))
      (fun a => G.tail a ∉ S)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp [Digraph.enteringArcs, Finset.mem_filter]; tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp [Finset.mem_filter]; tauto
  refine ⟨key, fun h1 h2 => ?_⟩
  linarith
