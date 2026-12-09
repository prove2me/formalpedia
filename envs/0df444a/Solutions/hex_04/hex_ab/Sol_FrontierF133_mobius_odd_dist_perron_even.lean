-- Prove2me | solution 1 for FrontierF133.mobius_odd_dist_perron_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:31:49.491739+00:00
-- url     : https://prove2.me/submissions/4a946192-f275-458d-9142-ce8110e3ef18

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (k : Nat) :
    ((2 * k + 2) * (2 * k + 2) - 2) % 2 = 0 := by
  have h1 : 2 * k + 2 = 2 * (k + 1) := by omega
  have h2 : (2 * k + 2) * (2 * k + 2) = 2 * ((k + 1) * (2 * (k + 1))) := by
    rw [h1, Nat.mul_assoc]
  have hsub : 2 * ((k + 1) * (2 * (k + 1))) - 2 = 2 * ((k + 1) * (2 * (k + 1)) - 1) := by omega
  rw [h2, hsub]
  omega
