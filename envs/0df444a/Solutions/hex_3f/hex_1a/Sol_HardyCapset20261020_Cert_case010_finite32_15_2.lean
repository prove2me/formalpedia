-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite32_15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:06.196609+00:00
-- url     : https://prove2.me/submissions/12232a0e-64fe-4504-bbe8-b853c28600cd

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 480+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[480+j.val]! else true) &&
    (if 480+j.val < certificate010.pool.size then localCoverB certificate010 (480+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
