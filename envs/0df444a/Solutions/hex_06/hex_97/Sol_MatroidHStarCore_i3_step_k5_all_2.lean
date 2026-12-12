-- Prove2me | solution 2 for MatroidHStarCore.i3_step_k5_all
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:41:24.059221+00:00
-- url     : https://prove2.me/submissions/d37327bd-2375-4fcd-b9c9-03bd5fca2d4b

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (hn : 412 ≤ n) :
    2 * (n + 1) ^ 2 < 3 * n ^ 2 ∧
    (n + 1) ^ 2 < 2 * (n - 3) ^ 2 ∧
    (n + 1) * (n - 5) * ((n + 1) * (n - 5)) < 2 * ((n - 3) * (n - 9) * ((n - 3) * (n - 9))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 412 := ⟨n - 412, by omega⟩
  have h1 : m + 412 - 3 = m + 409 := by omega
  have h2 : m + 412 - 5 = m + 407 := by omega
  have h3 : m + 412 - 9 = m + 403 := by omega
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le m, Nat.zero_le (m*m), Nat.zero_le (m*m*m), Nat.zero_le (m*m*m*m)]
