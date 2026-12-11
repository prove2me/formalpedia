-- Prove2me | solution 2 for LrsStructureRecovery.T06_gabidulin_strict_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:23:32.917064+00:00
-- url     : https://prove2.me/submissions/b5128502-c549-4e07-aa07-6a921e58fb01

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    (t + 1) * k - (k + t) = t * (k - 1) ∧ 0 < t * (k - 1) := by
  have h1 : t * (k - 1) + (k + t) = (t + 1) * k := by
    have hmul : t * (k - 1) + t * 1 = t * k := by
      rw [← Nat.mul_add]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
    have htk : t * k + k = (t + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpos : 0 < t * (k - 1) := Nat.mul_pos (by omega) (by omega)
  exact ⟨by omega, hpos⟩
