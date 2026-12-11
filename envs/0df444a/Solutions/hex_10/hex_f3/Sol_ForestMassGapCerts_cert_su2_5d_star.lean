-- Prove2me | solution 1 for ForestMassGapCerts.cert_su2_5d_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:49:51.007224+00:00
-- url     : https://prove2.me/submissions/68faaf7d-3b77-4ff0-8658-28f9c5042b91

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution    : starContracts 5 531 8000 := by unfold starContracts; decide
