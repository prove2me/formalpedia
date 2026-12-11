-- Prove2me | solution 1 for ModPHammingCapacity.zwPow_one_minus_step6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:25:23.305893+00:00
-- url     : https://prove2.me/submissions/bb3bd721-e665-4f0a-a24c-7bc50f48ad26

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (k : Nat) :
    zwPow (1, -1) (k + 6) =
    ((-27 : Int) * (zwPow (1, -1) k).1, (-27 : Int) * (zwPow (1, -1) k).2) := by
  simp only [zwPow, zwMul]
  generalize zwPow (1, -1) k = z
  obtain ⟨a, b⟩ := z
  ext <;> simp <;> ring
