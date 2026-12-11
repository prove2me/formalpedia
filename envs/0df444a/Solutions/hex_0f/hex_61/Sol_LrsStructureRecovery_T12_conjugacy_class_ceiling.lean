-- Prove2me | solution 1 for LrsStructureRecovery.T12_conjugacy_class_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:14:54.654032+00:00
-- url     : https://prove2.me/submissions/5dca326c-d56c-4ace-a967-a5afce4b4ff2

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (q ell : Nat) (hq : 2 ≤ q) (hell : ell ≤ q - 1) :
    ell < q ∧ (q = 2 → ell ≤ 1) := by omega
