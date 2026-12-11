-- Prove2me | solution 1 for NielsenSemitaLogic.propertyT_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:22:30.741402+00:00
-- url     : https://prove2.me/submissions/0e4c377d-98ce-4f1b-a921-8da3ff8d8bbf

import Mathlib
import Definitions.hex_f8.hex_6c.Def_NS_IsometricRep

open NielsenSemitaLogic

theorem solution {G : Type} [Group G] (hT : HasPropertyT G) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ρ : IsometricRep G H),
        (∀ w : H, IsInvariant ρ w → w = 0) →
          ∀ v : H, v ≠ 0 → ∃ g : G, ε * ‖v‖ ≤ ‖ρ.act g v - v‖ := by
  obtain ⟨ε, hε, h⟩ := hT
  refine ⟨ε, hε, ?_⟩
  intro H _ _ ρ hinv v hv
  by_contra hcon
  push_neg at hcon
  obtain ⟨w, hw0, hw⟩ := h H ρ ⟨v, hv, hcon⟩
  exact hw0 (hinv w hw)
