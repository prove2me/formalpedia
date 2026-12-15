-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:59.323788+00:00
-- url     : https://prove2.me/submissions/3d52f6aa-985a-4003-874f-3c79d367ac54

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 204+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[204+j.val]! else true) &&
    (if 204+j.val < certificate028.pool.size then localCoverB certificate028 (204+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
