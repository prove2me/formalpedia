-- Prove2me | solution 2 for LrsStructureRecovery.T09_shortening_t1_collapse_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:24:13.68331+00:00
-- url     : https://prove2.me/submissions/74553f03-098e-489b-ab2a-464ffc8e1077

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (k' delta : Nat) (h : delta + 1 < k') :
    k' + 1 + delta < 2 * k' := by
  omega
