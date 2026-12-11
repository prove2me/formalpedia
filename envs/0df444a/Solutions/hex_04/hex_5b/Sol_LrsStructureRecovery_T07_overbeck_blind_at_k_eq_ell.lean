-- Prove2me | solution 1 for LrsStructureRecovery.T07_overbeck_blind_at_k_eq_ell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:24:24.14085+00:00
-- url     : https://prove2.me/submissions/836b6bc7-8118-4a54-a37c-84ffb475efe1

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (ell t : Nat) : (t + 1 - ell) * (ell - ell) = 0 := by simp
