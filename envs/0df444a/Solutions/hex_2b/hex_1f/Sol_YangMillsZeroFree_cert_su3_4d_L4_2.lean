-- Prove2me | solution 2 for YangMillsZeroFree.cert_su3_4d_L4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:02:59.964377+00:00
-- url     : https://prove2.me/submissions/d533e0ae-9429-4f54-be8f-17dd17df4b26

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU3Cert 10 true
      65553350 5232675 6236 59000000 273000000 1128000000 1351000000 1128000000 = true := by
  decide
