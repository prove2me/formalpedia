-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.open_ladder_area_perimeter_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:57:19.086661+00:00
-- url     : https://prove2.me/submissions/8ecdce99-f9a1-4f74-a50b-cad6120b9d71

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (R : Nat) :
    let area := R
    let perim := 2 * R + 2
    perim = 2 * area + 2 := by
  omega
