-- Prove2me | solution 1 for NevoPeevaHallEngine.neighbor_eq_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:55:02.28618+00:00
-- url     : https://prove2.me/submissions/c5503327-752b-4490-9868-641c872543b8

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_50.hex_fe.Thm_NevoPeevaHallEngine_anyFin_eq_false_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = false ↔ ∀ u : Fin n, X u = true → G.adj u v = false := by
  unfold neighbor
  rw [anyFin_eq_false_iff]
  constructor
  · intro h u hXu
    have := h u
    rw [hXu] at this; exact this
  · intro h u
    cases hXu : X u with
    | false => rfl
    | true => simp [h u hXu]
