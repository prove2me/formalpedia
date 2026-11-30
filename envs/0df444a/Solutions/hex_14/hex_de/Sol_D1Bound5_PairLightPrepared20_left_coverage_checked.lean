-- Prove2me | solution 1 for D1Bound5.PairLightPrepared20.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:30:52.849258+00:00
-- url     : https://prove2.me/submissions/ef531d54-f24c-4cf1-b9c1-33123efdfcff

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_33.hex_45.Def_D1Bound5_SmallPairLightData20_Definitions_002
import Theorems.hex_54.hex_35.Thm_D1Bound5_PairLightAdaptivePrepared20_left_coverage_checked

section
namespace D1Bound5.PairLightPrepared20
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (leftCached.map Prod.fst = leftVertices) = true :=
  PairLightAdaptivePrepared20.left_coverage_checked







end D1Bound5.PairLightPrepared20
end
