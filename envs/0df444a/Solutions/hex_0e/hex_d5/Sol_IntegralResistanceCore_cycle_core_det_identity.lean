-- Prove2me | solution 1 for IntegralResistanceCore.cycle_core_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:21.970358+00:00
-- url     : https://prove2.me/submissions/a9d824e7-b8d1-4ce9-83d5-fccdc0841a15

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (N S : Nat) (hN : 2 ≤ N)
    (hS : 3 * S = N * (N - 1) * (N - 2)) :
    3 * (2 * N * (N - 1) * (N - 1)) = 3 * (4 * S) + 2 * N * (N - 1) * (N + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have e1 : M + 2 - 1 = M + 1 := by omega
  have e2 : M + 2 - 2 = M := by omega
  rw [e1, e2] at hS
  rw [e1]
  grind
