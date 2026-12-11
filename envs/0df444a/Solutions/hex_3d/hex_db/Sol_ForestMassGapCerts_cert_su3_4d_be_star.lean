-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_4d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:50:30.397765+00:00
-- url     : https://prove2.me/submissions/8854d7df-ce66-4f81-9da1-454f9c5239af

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 3 * 263 < 9 * 1000 ∧ starContracts 4 (cBE_num 263) (cBE_den 3 4 263 1000) := by
  unfold cBE_num cBE_den starContracts; decide
