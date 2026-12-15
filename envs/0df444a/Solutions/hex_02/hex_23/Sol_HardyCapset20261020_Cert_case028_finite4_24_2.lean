-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_24
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:27.528368+00:00
-- url     : https://prove2.me/submissions/129a4c5b-f7c1-42c4-8f66-80436548c08d

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 96+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate028.pool.size then localCoverB certificate028 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
