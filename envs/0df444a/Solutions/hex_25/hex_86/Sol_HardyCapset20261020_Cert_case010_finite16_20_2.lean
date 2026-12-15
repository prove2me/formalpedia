-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:41.990365+00:00
-- url     : https://prove2.me/submissions/2961ccd6-f00a-4806-bc1a-7ece9e7dfd53

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 320+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate010.pool.size then localCoverB certificate010 (320+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
