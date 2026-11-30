-- Prove2me | solution 1 for D1Bound5.PairLightPrepared7.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:32:19.77134+00:00
-- url     : https://prove2.me/submissions/3a7f8181-2f02-4366-9f02-14dfcc615fa2

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_89.hex_06.Def_D1Bound5_SmallPairLightData7RightVertices_Definitions
import Theorems.hex_c9.hex_05.Thm_D1Bound5_PairLightAdaptivePrepared7_right_coverage_checked

section
namespace D1Bound5.PairLightPrepared7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (rightCached.map Prod.fst = rightVertices) = true :=
  PairLightAdaptivePrepared7.right_coverage_checked







end D1Bound5.PairLightPrepared7
end
