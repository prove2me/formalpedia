-- Prove2me | solution 3 for GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses.endpointLogTwo_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:56.051648+00:00
-- url     : https://prove2.me/submissions/08d9e79a-594d-4db1-b542-43f28b72cce0

import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_4b.hex_05.Def_GeneralCK_E8TAxisFirstCellEndpointWitnesses_data

open GeneralCK GeneralCK.Certificates GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses
open Set GeneralCK.Certificates.DyadicInterval GeneralCK.Certificates.E8TAxisStableInterval GeneralCK.Certificates.E8TAxisStableScalar
open GeneralCK.Certificates.E8TAxisFirstCellInverseCoverage GeneralCK.Certificates.E8TAxisOneCellGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem solution :
    logBoxCheck (ofInt precision 2) endpointLogTwo fastLogWitness = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold logBoxCheck; try unfold ofInt; try unfold precision; first | rfl | ring | abel | norm_num | simp_all | grind)
