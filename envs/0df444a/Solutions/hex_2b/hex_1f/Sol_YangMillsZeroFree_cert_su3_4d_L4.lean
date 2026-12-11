-- Prove2me | solution 1 for YangMillsZeroFree.cert_su3_4d_L4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:01:22.679907+00:00
-- url     : https://prove2.me/submissions/6502b28a-f734-4d98-99f3-1b0a6d132790

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU3Cert 10 true
      65553350 5232675 6236 59000000 273000000 1128000000 1351000000 1128000000 = true := by decide +kernel
