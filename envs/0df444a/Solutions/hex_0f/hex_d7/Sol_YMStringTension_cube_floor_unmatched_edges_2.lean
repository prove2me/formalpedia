-- Prove2me | solution 2 for YMStringTension.cube_floor_unmatched_edges
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:53:11.998976+00:00
-- url     : https://prove2.me/submissions/f0e82c64-8b7a-4f4c-98c6-d28c5901c8d1

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (shared : Nat) (hshared : shared <= 4) :
    12 - 2 * shared >= 4 := by omega
