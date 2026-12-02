-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftInjOnInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:51:18.817776+00:00
-- url     : https://prove2.me/submissions/5e074730-079d-4a2a-9190-bc808852429c

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1}) := by
  intro a ha b hb hab
  have ha_tail : s < a.1 := ha.2
  have hb_tail : s < b.1 := hb.2
  simp only at hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have ha_le : s ≤ a.1 := le_of_lt ha_tail
  have hb_le : s ≤ b.1 := le_of_lt hb_tail
  have ha_eq : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le ha_le
  have hb_eq : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hb_le
  have hfst : a.1 = b.1 := by
    calc a.1 = (a.1 - s) + s := ha_eq.symm
    _ = (b.1 - s) + s := by rw [h1]
    _ = b.1 := hb_eq
  exact Prod.ext hfst h2
