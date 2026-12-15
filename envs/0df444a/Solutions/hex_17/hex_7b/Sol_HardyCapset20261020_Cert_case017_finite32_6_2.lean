-- Prove2me | solution 2 for HardyCapset20261020.Cert.case017_finite32_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:46:59.200035+00:00
-- url     : https://prove2.me/submissions/dcd8fec9-fddf-43bb-9175-70815a00923f

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 192+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate017.pool.size then localCoverB certificate017 (192+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
