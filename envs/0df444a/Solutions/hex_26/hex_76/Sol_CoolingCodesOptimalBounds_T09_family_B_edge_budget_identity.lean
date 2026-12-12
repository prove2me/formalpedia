-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T09_family_B_edge_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:43:08.912839+00:00
-- url     : https://prove2.me/submissions/871dd577-fd0a-4612-99ac-8b694c9eac99

import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 1) * (2 * w - 2)) = 2 * ((2 * w - 3) * (ell * w) + ell) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 4 := ⟨w - 4, by omega⟩
  have h1 : 2 * (m + 4) - 1 = 2 * m + 7 := by omega
  have h2 : 2 * (m + 4) - 2 = 2 * m + 6 := by omega
  have h3 : 2 * (m + 4) - 3 = 2 * m + 5 := by omega
  rw [h1, h2, h3]; ring
