-- Prove2me | solution 2 for HardyCapset20261020.Cert.case185_finite32_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:42:31.950611+00:00
-- url     : https://prove2.me/submissions/b3945e21-2ee2-43e0-8aed-7d9fd7858578

import Definitions.hex_59.hex_43.Def_HardyCapsetCertificate18520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 96+j.val < certificate185.rows.size then rowB certificate185 certificate185.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate185.pool.size then localCoverB certificate185 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
