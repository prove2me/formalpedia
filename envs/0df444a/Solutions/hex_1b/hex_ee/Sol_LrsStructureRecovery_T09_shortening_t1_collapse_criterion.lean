-- Prove2me | solution 1 for LrsStructureRecovery.T09_shortening_t1_collapse_criterion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:24:29.055027+00:00
-- url     : https://prove2.me/submissions/6bf281cf-77b6-4ba1-980e-93093d660a86

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (k' delta : Nat) (h : delta + 1 < k') : k' + 1 + delta < 2 * k' := by omega
