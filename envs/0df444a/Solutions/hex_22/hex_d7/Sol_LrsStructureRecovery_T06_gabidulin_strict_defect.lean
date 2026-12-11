-- Prove2me | solution 1 for LrsStructureRecovery.T06_gabidulin_strict_defect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:25:08.308585+00:00
-- url     : https://prove2.me/submissions/b2829130-e2c5-49dd-8493-afcbd3ba6388

import Mathlib.Tactic
import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    (t + 1) * k - (k + t) = t * (k - 1) ∧ 0 < t * (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · have : (s + 1 + 1) * (m + 1) = (m + 1 + (s + 1)) + (s + 1) * m := by ring
    omega
  · exact Nat.mul_pos (by omega) (by omega)
