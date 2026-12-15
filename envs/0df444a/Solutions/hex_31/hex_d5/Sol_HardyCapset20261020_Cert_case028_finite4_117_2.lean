-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_117
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:48.509901+00:00
-- url     : https://prove2.me/submissions/2005fdfe-a2f0-44da-84c6-aead4b8f7c77

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 468+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[468+j.val]! else true) &&
    (if 468+j.val < certificate028.pool.size then localCoverB certificate028 (468+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
