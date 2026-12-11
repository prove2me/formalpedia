-- Prove2me | solution 2 for ExteriorOperatorJensen.nonsym_circulant_spectral_det_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:11:18.964678+00:00
-- url     : https://prove2.me/submissions/f830d170-3661-4d6a-b393-6d3ffd4e0b3e

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    121 = 11 * 11 ∧ 144 = 12 * 12 ∧ 12 > 11 := by
  decide
