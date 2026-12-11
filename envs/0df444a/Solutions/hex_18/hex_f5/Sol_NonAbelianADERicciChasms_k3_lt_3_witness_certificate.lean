-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_lt_3_witness_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:50:59.167386+00:00
-- url     : https://prove2.me/submissions/4632b1f0-b8b0-4612-9c75-ee1c08ad8088

import Mathlib
import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (L2_num L2_den : Int) (hd : 0 < L2_den)
    (hL : 9 * L2_den ≤ 13 * L2_num) :
    0 < 4 * (L2_num * L2_num) + 6 * (L2_num * L2_den) - 5 * (L2_den * L2_den) := by
  nlinarith [mul_pos hd hd, mul_nonneg (sub_nonneg.2 hL) hd.le, mul_nonneg (sub_nonneg.2 hL) (sub_nonneg.2 hL)]
