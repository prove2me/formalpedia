-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:28.145066+00:00
-- url     : https://prove2.me/submissions/414c853d-b406-44de-b8e1-d596e8419e4a

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 224+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[224+j.val]! else true) &&
    (if 224+j.val < certificate149.pool.size then localCoverB certificate149 (224+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
