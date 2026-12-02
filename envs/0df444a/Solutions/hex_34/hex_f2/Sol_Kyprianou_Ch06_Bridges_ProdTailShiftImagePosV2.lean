-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftImagePosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:36:14.566824+00:00
-- url     : https://prove2.me/submissions/8283ba56-9148-45a9-a4a9-2f61557d8164

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} ⊆ {b : NNReal × E | 0 < b.1} := by
  intro b hb
  simp only [Set.mem_image, Set.mem_ofPred_eq] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  simp only [Set.mem_ofPred_eq]
  exact tsub_pos_of_lt ha
