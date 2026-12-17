-- Prove2me | solution 1 for Farhat2026.common_valuation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:13:00.271677+00:00
-- url     : https://prove2.me/submissions/6f13b636-d1c9-418f-8689-6a433048a2c0

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib
namespace Farhat2026

open Finset

theorem _root_.solution {M : Type*} [Fintype M] [DecidableEq M] (v : M → ℚ) (n : ℕ) (μ : ℚ)
    (h : IsMMS v n μ) :
    ∃ A : Fin n → Finset M, copyCost A = 0 ∧ IsMMSAlloc (fun _ => v) (fun _ => μ) A := by
  obtain ⟨⟨f, hf⟩, -⟩ := h
  refine ⟨partBundle f, ?_, fun a => hf a⟩
  unfold copyCost
  apply Finset.sum_eq_zero
  intro g _
  have : recipients (partBundle f) g ≤ 1 := by
    unfold recipients
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp [partBundle] at ha hb
    rw [← ha, ← hb]
  omega

end Farhat2026

