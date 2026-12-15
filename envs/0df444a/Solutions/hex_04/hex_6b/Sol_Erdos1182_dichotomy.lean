-- Prove2me | solution 1 for Erdos1182.dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:58:11.036674+00:00
-- url     : https://prove2.me/submissions/149b9dcd-a7fc-4777-a5c4-8e84d0994c7d

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic
import Theorems.hex_1d.hex_48.Thm_Erdos1182_big_nbhd

open Finset
open Erdos1182
theorem solution {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ ∨
      ∀ x, (univ.filter (C.Adj x)).card ≤ n - 1 := by
  by_cases h : ∃ x, n ≤ (univ.filter (C.Adj x)).card
  · obtain ⟨x, hx⟩ := h
    rcases big_nbhd C x hx G with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at h
    exact Or.inr (Or.inr fun x => by have := h x; lia)
