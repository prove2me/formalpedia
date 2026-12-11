-- Prove2me | solution 1 for CrissCrossDeletion.T14_eps_lt_one_implies_redundancy_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:31:52.780192+00:00
-- url     : https://prove2.me/submissions/21d744b8-5d36-46e1-90ce-ac1689f62e14

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (q eps_num eps_den : Nat)
    (hq : 2 ≤ q) (_hden : 0 < eps_den) (hlt : eps_num < eps_den) :
    eps_den + eps_num < q * eps_den := by
  have h2 : 2 * eps_den ≤ q * eps_den := Nat.mul_le_mul_right eps_den hq
  omega
