-- Prove2me | solution 2 for HardyCapset20261020.Cert.case029_finite32_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:47.127013+00:00
-- url     : https://prove2.me/submissions/c72dfc5d-0652-4244-98b5-b2e851d9c0d2

import Definitions.hex_bc.hex_1f.Def_HardyCapsetCertificate02920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 224+j.val < certificate029.rows.size then rowB certificate029 certificate029.rows[224+j.val]! else true) &&
    (if 224+j.val < certificate029.pool.size then localCoverB certificate029 (224+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
