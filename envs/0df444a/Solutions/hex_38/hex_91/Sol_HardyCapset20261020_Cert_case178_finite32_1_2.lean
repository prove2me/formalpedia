-- Prove2me | solution 2 for HardyCapset20261020.Cert.case178_finite32_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:59.316949+00:00
-- url     : https://prove2.me/submissions/1cd6c7c4-20b1-4b34-8813-86e5448f8a00

import Definitions.hex_6a.hex_70.Def_HardyCapsetCertificate17820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 32+j.val < certificate178.rows.size then rowB certificate178 certificate178.rows[32+j.val]! else true) &&
    (if 32+j.val < certificate178.pool.size then localCoverB certificate178 (32+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
