-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftInjectiveV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:39:11.244663+00:00
-- url     : https://prove2.me/submissions/0d2e7417-d97f-4dc5-bda7-3d49291e22d4

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only at hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have ha_le : s ≤ a.1 := le_of_lt ha
  have hb_le : s ≤ b.1 := le_of_lt hb
  have ha_eq : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le ha_le
  have hb_eq : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hb_le
  have hfst : a.1 = b.1 := by
    calc a.1 = (a.1 - s) + s := ha_eq.symm
    _ = (b.1 - s) + s := by rw [h1]
    _ = b.1 := hb_eq
  have hsnd : a.2 = b.2 := h2
  exact Prod.ext hfst hsnd
