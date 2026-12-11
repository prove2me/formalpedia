-- Prove2me | solution 2 for LrsStructureRecovery.T05_gabidulin_specialization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:23:21.53427+00:00
-- url     : https://prove2.me/submissions/7744af25-84af-47ac-8595-0e7abffd900b

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (k t : Nat) :
    1 * k + 1 * (t - 1 + 1) = k + t ∨ t = 0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ t' =>
    left
    omega
