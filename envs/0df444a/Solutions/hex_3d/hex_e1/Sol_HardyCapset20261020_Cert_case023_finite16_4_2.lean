-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite16_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:58.718486+00:00
-- url     : https://prove2.me/submissions/1974a9bd-d96d-4d82-91d1-c39129d09b2a

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 64+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[64+j.val]! else true) &&
    (if 64+j.val < certificate023.pool.size then localCoverB certificate023 (64+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
