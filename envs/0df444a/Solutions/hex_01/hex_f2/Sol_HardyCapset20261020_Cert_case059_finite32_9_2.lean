-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.65678+00:00
-- url     : https://prove2.me/submissions/413bd4b1-fa8b-4e54-8906-08b5bd873c14

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 288+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[288+j.val]! else true) &&
    (if 288+j.val < certificate059.pool.size then localCoverB certificate059 (288+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
