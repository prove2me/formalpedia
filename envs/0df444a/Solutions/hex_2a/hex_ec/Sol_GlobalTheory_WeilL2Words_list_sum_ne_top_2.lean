-- Prove2me | solution 2 for GlobalTheory.WeilL2Words.list_sum_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:30:22.835413+00:00
-- url     : https://prove2.me/submissions/9f6adf8b-1db1-4cb1-8edb-00b24ef3bdb8

import Mathlib

set_option autoImplicit false
open MeasureTheory

theorem solution {l : List ENNReal} (h : ∀ a ∈ l, a ≠ ⊤) : l.sum ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    exact ENNReal.add_ne_top.2 ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩
