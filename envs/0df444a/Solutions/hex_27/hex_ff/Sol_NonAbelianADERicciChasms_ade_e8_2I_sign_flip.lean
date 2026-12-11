-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_e8_2I_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:48:48.723197+00:00
-- url     : https://prove2.me/submissions/148588fc-6dec-4d0f-ba85-a3b1e9da5bc6

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution :
    ((9 : Int) * 9 > 16 * 5)
    ∧ ((0 - (-1)) * ((0 - (-1)) * (0 - (-1)) - 1 * 1)
       - 1 * (1 * (0 - (-1)) - 1 * 1)
       + 1 * (1 * 1 - (0 - (-1)) * 1) = 0) := by
  omega
