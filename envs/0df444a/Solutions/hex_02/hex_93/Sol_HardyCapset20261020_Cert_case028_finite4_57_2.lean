-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:58.865023+00:00
-- url     : https://prove2.me/submissions/ee0847b6-581f-4082-bcf4-3e1c9619f184

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 228+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[228+j.val]! else true) &&
    (if 228+j.val < certificate028.pool.size then localCoverB certificate028 (228+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
