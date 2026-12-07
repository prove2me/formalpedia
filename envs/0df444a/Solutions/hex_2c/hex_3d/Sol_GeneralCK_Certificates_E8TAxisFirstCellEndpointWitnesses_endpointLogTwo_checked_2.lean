-- Prove2me | solution 2 for GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses.endpointLogTwo_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:38.696514+00:00
-- url     : https://prove2.me/submissions/8dca7323-3c8b-4da6-ac4a-bab8d5934967

import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_4b.hex_05.Def_GeneralCK_E8TAxisFirstCellEndpointWitnesses_data

open GeneralCK GeneralCK.Certificates GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses
open Set GeneralCK.Certificates.DyadicInterval GeneralCK.Certificates.E8TAxisStableInterval GeneralCK.Certificates.E8TAxisStableScalar
open GeneralCK.Certificates.E8TAxisFirstCellInverseCoverage GeneralCK.Certificates.E8TAxisOneCellGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem solution :
    logBoxCheck (ofInt precision 2) endpointLogTwo fastLogWitness = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
