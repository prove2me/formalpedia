-- Prove2me | solution 2 for SpatialStringTensionCerts.zn_weight_floor_additive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:06:47.159964+00:00
-- url     : https://prove2.me/submissions/450fbc23-c982-4ea7-b2c3-8491da3c67e2

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (kN R S extra : Nat) :
    kN * (R * S) ≤ kN * (R * S) + extra := by
  omega
