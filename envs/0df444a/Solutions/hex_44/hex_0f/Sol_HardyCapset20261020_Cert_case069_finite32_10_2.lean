-- Prove2me | solution 2 for HardyCapset20261020.Cert.case069_finite32_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:20.38538+00:00
-- url     : https://prove2.me/submissions/0becf275-cce1-44e1-8f5c-9cc6121bff13

import Definitions.hex_ae.hex_f7.Def_HardyCapsetCertificate06920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 320+j.val < certificate069.rows.size then rowB certificate069 certificate069.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate069.pool.size then localCoverB certificate069 (320+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
