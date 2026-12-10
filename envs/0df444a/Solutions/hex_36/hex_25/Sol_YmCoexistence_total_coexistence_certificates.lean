-- Prove2me | solution 1 for YmCoexistence.total_coexistence_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:29:48.199209+00:00
-- url     : https://prove2.me/submissions/019d77f5-b23b-4b7e-9082-9db0ca359044

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution :
    allRecords.length = 24 ∧
    (allRecords.filter (fun r => r.dimD == 2)).length = 12 ∧
    (allRecords.filter (fun r => r.dimD == 3)).length = 12 := by
  decide +kernel
