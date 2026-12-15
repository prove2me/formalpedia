-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:46.766556+00:00
-- url     : https://prove2.me/submissions/4c4cf6c2-70da-4de9-b145-15445e553712

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 240+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[240+j.val]! else true) &&
    (if 240+j.val < certificate011.pool.size then localCoverB certificate011 (240+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
