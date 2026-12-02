-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftImagePosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:34:15.078595+00:00
-- url     : https://prove2.me/submissions/75f9f959-4151-4571-9c01-66f463e82eb0

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) :
    (∀ a : NNReal × E, s < a.1 → 0 < ((a.1 - s, a.2) : NNReal × E).1) ∧
    (∀ a : NNReal × E, s < a.1 → s ≤ a.1 ∧ 0 ≤ a.1 - s) ∧
    ((fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆ {b : NNReal × E | 0 < b.1}) ∧
    (∀ a : NNReal × E, s < a.1 → (a.1 - s) + s = a.1) := by
  have hpos : ∀ a : NNReal × E, s < a.1 → 0 < ((a.1 - s, a.2) : NNReal × E).1 := by
    intro a ha
    have hlt : s < a.1 := ha
    have hgt : 0 < a.1 - s := tsub_pos_of_lt hlt
    simpa using hgt
  have hle : ∀ a : NNReal × E, s < a.1 → s ≤ a.1 ∧ 0 ≤ a.1 - s := by
    intro a ha
    have hlt : s < a.1 := ha
    have hle1 : s ≤ a.1 := le_of_lt hlt
    have hnn : 0 ≤ a.1 - s := bot_le
    exact ⟨hle1, hnn⟩
  have himg : (fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆
      {b : NNReal × E | 0 < b.1} := by
    intro b hb
    obtain ⟨a, ha_mem, rfl⟩ := hb
    have hmem : s < a.1 := by
      simpa only [Set.mem_ofPred_eq] using ha_mem
    have hgt : 0 < a.1 - s := tsub_pos_of_lt hmem
    simpa only [Set.mem_ofPred_eq] using hgt
  have hres : ∀ a : NNReal × E, s < a.1 → (a.1 - s) + s = a.1 := by
    intro a ha
    have hlt : s < a.1 := ha
    have hle1 : s ≤ a.1 := le_of_lt hlt
    have hcan : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le hle1
    calc (a.1 - s) + s = (a.1 - s) + s := rfl
      _ = a.1 := hcan
  exact ⟨hpos, hle, himg, hres⟩
