-- Prove2me | solution 2 for HardyCapset20261020.Cert.case063_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:45.630976+00:00
-- url     : https://prove2.me/submissions/cdc00b43-6ec0-413b-8943-bd7ff51f1a1e

import Definitions.hex_df.hex_34.Def_HardyCapsetCertificate06320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate063.rows.size then rowB certificate063 certificate063.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate063.pool.size then localCoverB certificate063 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
