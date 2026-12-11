-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_3d_be_forest3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:50:47.222885+00:00
-- url     : https://prove2.me/submissions/9ae3b0fe-9d22-48e7-82f7-ad34a477c33b

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 2 * 409 < 9 * 1000 ∧ 7 * cBE_num 409 < cBE_den 3 3 409 1000 := by
  unfold cBE_num cBE_den; decide
