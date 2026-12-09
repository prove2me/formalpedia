-- Prove2me | solution 1 for CriticalSparseQ2.step1_degeneracy_excess_ge3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:34:52.475694+00:00
-- url     : https://prove2.me/submissions/ca98edac-0036-4db0-bf80-9a5486564605

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open CriticalSparseQ2

theorem solution (delta t : Nat) (hd : 3 ≤ delta)
    (heuler : (delta - 2) * (delta + 1) + 4 ≤ 2 * t) :
    delta + 1 ≤ t := by
  obtain ⟨e, rfl⟩ : ∃ e, delta = e + 3 := ⟨delta - 3, by omega⟩
  have h2 : e + 3 - 2 = e + 1 := by omega
  rw [h2] at heuler
  nlinarith
