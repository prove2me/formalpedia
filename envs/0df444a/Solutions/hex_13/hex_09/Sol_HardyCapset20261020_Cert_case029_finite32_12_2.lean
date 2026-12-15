-- Prove2me | solution 2 for HardyCapset20261020.Cert.case029_finite32_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.820349+00:00
-- url     : https://prove2.me/submissions/d8cf65a4-40c8-4e81-b87c-436cb62f277d

import Definitions.hex_bc.hex_1f.Def_HardyCapsetCertificate02920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 384+j.val < certificate029.rows.size then rowB certificate029 certificate029.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate029.pool.size then localCoverB certificate029 (384+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
