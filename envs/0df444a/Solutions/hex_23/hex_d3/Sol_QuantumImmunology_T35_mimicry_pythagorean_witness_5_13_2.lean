-- Prove2me | solution 2 for QuantumImmunology.T35_mimicry_pythagorean_witness_5_13
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T04:38:09.955561+00:00
-- url     : https://prove2.me/submissions/516784cf-b1bc-475b-8beb-ba0d303e6984

import Mathlib.Data.Int.Basic
import Mathlib.Tactic

theorem solution :
    ((-124 : Int) * 1 + 30 * 5 = 26 * 1) ∧
    (30 * 1 + 20 * 5 = 26 * 5) ∧
    (1 * 1 + 5 * 5 = 26) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
