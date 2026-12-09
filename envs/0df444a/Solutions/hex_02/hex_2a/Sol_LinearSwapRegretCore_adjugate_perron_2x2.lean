-- Prove2me | solution 1 for LinearSwapRegretCore.adjugate_perron_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:55:02.235102+00:00
-- url     : https://prove2.me/submissions/208a6170-af8a-42db-b884-88a0bae2332e

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem solution (D a b : Int) :
    (a * b + b * (D - a) = D * b) ∧
    ((D - a) * b + (D - b) * (D - a) = D * (D - a)) ∧
    ((0 ≤ b ∧ a ≤ D) → (0 ≤ b ∧ 0 ≤ D - a)) := by
  refine ⟨?_, ?_, fun ⟨hb, ha⟩ => ⟨hb, by omega⟩⟩
  · rw [Int.mul_sub, Int.mul_comm b a, Int.mul_comm b D]; omega
  · rw [Int.mul_comm (D - a) b, ← Int.add_mul]
    have h1 : b + (D - b) = D := by omega
    rw [h1]
