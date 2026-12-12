-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T13_t2_strict_edge_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:46:43.134243+00:00
-- url     : https://prove2.me/submissions/201e3a91-3c8e-4845-9084-ba045515d198

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w : Nat) (hw : 4 ≤ w) :
    2 * (w * w) < 3 * (w * (w - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
  have s1 : k + 4 - 1 = k + 3 := by omega
  rw [s1]
  simp only [Nat.add_mul, Nat.mul_add]
  omega
