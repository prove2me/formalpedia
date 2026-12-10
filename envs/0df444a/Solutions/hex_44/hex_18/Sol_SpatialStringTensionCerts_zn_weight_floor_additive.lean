-- Prove2me | solution 1 for SpatialStringTensionCerts.zn_weight_floor_additive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:06:38.205774+00:00
-- url     : https://prove2.me/submissions/c5b1dba3-5c35-469e-9939-1acd69ded1fd

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (kN R S extra : Nat) :
    kN * (R * S) ≤ kN * (R * S) + extra :=
  Nat.le_add_right (kN * (R * S)) extra
