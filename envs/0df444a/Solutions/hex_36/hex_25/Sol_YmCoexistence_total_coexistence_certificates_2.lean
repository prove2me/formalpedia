-- Prove2me | solution 2 for YmCoexistence.total_coexistence_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:19:38.919818+00:00
-- url     : https://prove2.me/submissions/bb21a6af-4818-45bf-9842-eaa38b8dfc94

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution :
    allRecords.length = 24 ∧
    (allRecords.filter (fun r => r.dimD == 2)).length = 12 ∧
    (allRecords.filter (fun r => r.dimD == 3)).length = 12 := by
  decide
