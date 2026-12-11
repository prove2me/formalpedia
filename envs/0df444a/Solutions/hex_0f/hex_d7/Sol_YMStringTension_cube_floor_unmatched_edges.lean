-- Prove2me | solution 1 for YMStringTension.cube_floor_unmatched_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:49:18.745464+00:00
-- url     : https://prove2.me/submissions/ec563a76-3297-4fed-a3b4-427529dc101a

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (shared : Nat) (hshared : shared <= 4) :
    12 - 2 * shared >= 4 := by omega
