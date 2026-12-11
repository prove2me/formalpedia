-- Prove2me | solution 2 for LrsStructureRecovery.T15_lrs_c05_gf3_6_k3_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:25:39.675235+00:00
-- url     : https://prove2.me/submissions/025e2041-a7a7-48ec-83a2-858118b5cd6c

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (2 * 3 + 2 * (2 - 2 + 1) = 8 ∧ 3 * 3 - 8 = 1) ∧
    (2 * 3 + 2 * (3 - 2 + 1) = 10 ∧ 4 * 3 - 10 = 2) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
