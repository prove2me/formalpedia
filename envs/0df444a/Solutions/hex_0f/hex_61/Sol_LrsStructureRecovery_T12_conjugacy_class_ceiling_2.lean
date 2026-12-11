-- Prove2me | solution 2 for LrsStructureRecovery.T12_conjugacy_class_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:25:00.010261+00:00
-- url     : https://prove2.me/submissions/c86217a1-27c2-4518-b37d-9d29532b6e06

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (q ell : Nat) (hq : 2 ≤ q) (hell : ell ≤ q - 1) :
    ell < q ∧ (q = 2 → ell ≤ 1) :=
  ⟨by omega, fun h => by omega⟩
