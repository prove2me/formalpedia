-- Prove2me | solution 1 for IntegralResistanceCore.balanced_bipartite_K_factor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:13:02.353835+00:00
-- url     : https://prove2.me/submissions/41bbf9ae-1b8d-4746-bc04-7e1deafdb386

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (a : Nat) (ha : 1 ≤ a) :
    (2 * a - 1) * (2 * a - 1) = 4 * ((a - 1) * (a - 1)) + (4 * a - 3) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have e1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
  have e2 : b + 1 - 1 = b := by omega
  have e3 : 4 * (b + 1) - 3 = 4 * b + 1 := by omega
  rw [e1, e2, e3]
  grind
