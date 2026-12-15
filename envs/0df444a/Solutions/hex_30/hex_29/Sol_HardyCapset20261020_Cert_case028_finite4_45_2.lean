-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:09.596233+00:00
-- url     : https://prove2.me/submissions/42616904-de2a-486b-952b-d2149c047d25

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 180+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[180+j.val]! else true) &&
    (if 180+j.val < certificate028.pool.size then localCoverB certificate028 (180+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
