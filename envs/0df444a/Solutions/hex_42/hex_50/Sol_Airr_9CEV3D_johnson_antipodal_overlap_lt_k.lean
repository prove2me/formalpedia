-- Prove2me | solution 1 for Airr_9CEV3D.johnson_antipodal_overlap_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:53:04.749228+00:00
-- url     : https://prove2.me/submissions/281bdd49-2b46-4e2c-aafb-db81c79ebb85

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    (k + 1) + (k + 1) - n < k := by omega
