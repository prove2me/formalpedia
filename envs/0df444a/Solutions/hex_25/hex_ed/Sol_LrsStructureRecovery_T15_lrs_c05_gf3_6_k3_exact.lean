-- Prove2me | solution 1 for LrsStructureRecovery.T15_lrs_c05_gf3_6_k3_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:14:08.984387+00:00
-- url     : https://prove2.me/submissions/7221109c-da41-4fd2-a337-ddf81823a3f9

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (2 * 3 + 2 * (2 - 2 + 1) = 8 ∧ 3 * 3 - 8 = 1) ∧
    (2 * 3 + 2 * (3 - 2 + 1) = 10 ∧ 4 * 3 - 10 = 2) := by decide
