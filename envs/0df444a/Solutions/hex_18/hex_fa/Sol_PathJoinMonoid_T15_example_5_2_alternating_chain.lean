-- Prove2me | solution 1 for PathJoinMonoid.T15_example_5_2_alternating_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:32:00.005564+00:00
-- url     : https://prove2.me/submissions/bc54a5f7-3a68-432f-aa60-72fb872ce3cf

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨-1, 0, 0, 0⟩ (k + 1) = ⟨if k % 2 = 0 then -1 else 1, 0, 0, 0⟩ := by
  induction k with
  | zero => decide
  | succ k ih =>
    show mul (mpow ⟨-1, 0, 0, 0⟩ (k + 1)) ⟨-1, 0, 0, 0⟩ = _
    rw [ih]
    by_cases h : k % 2 = 0
    · have h2 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h2, mul]
    · have h2 : (k + 1) % 2 = 0 := by omega
      simp [h, h2, mul]
