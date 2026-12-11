-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_dn_reflection_chasm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:47:24.74437+00:00
-- url     : https://prove2.me/submissions/4161b060-de30-4f32-902e-0987d6a07ce9

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (n : Int) (hn : 3 ≤ n) :
    2 < n := by
  omega
