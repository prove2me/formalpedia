-- Prove2me | solution 2 for LrsStructureRecovery.T07_overbeck_blind_at_k_eq_ell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:23:45.519024+00:00
-- url     : https://prove2.me/submissions/93f3c917-1eb9-4617-a18a-89571f1684eb

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (ell t : Nat) :
    (t + 1 - ell) * (ell - ell) = 0 := by
  simp
