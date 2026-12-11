-- Prove2me | solution 1 for ExteriorOperatorJensen.nonsym_circulant_spectral_det_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:51.163197+00:00
-- url     : https://prove2.me/submissions/7645cd4b-2ff7-471c-b7f8-06ee7e4a853f

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    121 = 11 * 11 ∧ 144 = 12 * 12 ∧ 12 > 11 := by
  decide
