-- Prove2me | solution 1 for ForestMassGapCerts.cert_su2_3d_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:49:28.278129+00:00
-- url     : https://prove2.me/submissions/060c6708-391e-44a6-9a5d-a05eec37d6d1

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution    : starContracts 3 561 4000 := by unfold starContracts; decide
