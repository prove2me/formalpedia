-- Prove2me | solution 1 for Erdos1182.big_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.339693+00:00
-- url     : https://prove2.me/submissions/7a612039-d517-4feb-9d2a-577e124a4446

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
theorem solution {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] (x : W) {n : ℕ}
    (hx : n ≤ (univ.filter (C.Adj x)).card) (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by
  classical
  set S := univ.filter (C.Adj x)
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, C.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    left
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained]
    intro hfree
    apply hfree {x, a, b}
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2, hab⟩
  · push Not at h
    right
    obtain ⟨e⟩ : Nonempty (Fin n ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hx)
    refine ⟨⟨⟨fun i => (e i).1, fun {i j} hij => ?_⟩, fun i j hij => e.injective
      (Subtype.ext hij)⟩⟩
    have hne : (e i).1 ≠ (e j).1 := fun h => G.ne_of_adj hij (e.injective (Subtype.ext h))
    exact ⟨hne, h _ (e i).2 _ (e j).2⟩
