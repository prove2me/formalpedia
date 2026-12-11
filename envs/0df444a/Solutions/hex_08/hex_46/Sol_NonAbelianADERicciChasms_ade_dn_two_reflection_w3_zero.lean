-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_dn_two_reflection_w3_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:47:41.35731+00:00
-- url     : https://prove2.me/submissions/ea3e63e6-a7cb-48b6-a322-ca79b4f3f616

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (ct : Int) :
    2 * (1 - ct) + 2 * (1 + ct) = 4 := by
  omega
