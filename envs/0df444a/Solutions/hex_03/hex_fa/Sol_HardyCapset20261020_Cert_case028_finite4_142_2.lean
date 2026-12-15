-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:24.190969+00:00
-- url     : https://prove2.me/submissions/b0d42fac-93fe-4678-9061-aaacfc9a3509

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 568+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[568+j.val]! else true) &&
    (if 568+j.val < certificate028.pool.size then localCoverB certificate028 (568+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
