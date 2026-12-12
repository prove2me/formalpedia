-- Prove2me | solution 2 for MatroidHStarCore.i3_step_k4_ch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:41:23.075966+00:00
-- url     : https://prove2.me/submissions/87581f30-efcf-429c-8b5c-b52b4159bb69

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (hn : 59 ≤ n) :
    (n + 1) * (n - 4) * ((n + 1) * (n - 4)) < 2 * ((n - 2) * (n - 7) * ((n - 2) * (n - 7))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 59 := ⟨n - 59, by omega⟩
  have h1 : m + 59 - 4 = m + 55 := by omega
  have h2 : m + 59 - 2 = m + 57 := by omega
  have h3 : m + 59 - 7 = m + 52 := by omega
  rw [h1, h2, h3]
  nlinarith [Nat.zero_le m, Nat.zero_le (m*m), Nat.zero_le (m*m*m), Nat.zero_le (m*m*m*m)]
