-- Prove2me | solution 2 for HardyCapset20261020.Cert.case178_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:59.306638+00:00
-- url     : https://prove2.me/submissions/2cd4b5cb-24c2-489a-ad9b-0b9af197d9ed

import Definitions.hex_6a.hex_70.Def_HardyCapsetCertificate17820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate178.rows.size then rowB certificate178 certificate178.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate178.pool.size then localCoverB certificate178 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
