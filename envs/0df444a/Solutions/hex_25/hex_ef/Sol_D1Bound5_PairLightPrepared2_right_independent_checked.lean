-- Prove2me | solution 1 for D1Bound5.PairLightPrepared2.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:45:12.583169+00:00
-- url     : https://prove2.me/submissions/10af4144-41bd-4a32-ba66-bbadbf9d17b0

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_5d.Def_D1Bound5_SmallPairLightAdaptiveData2_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_84.hex_44.Def_D1Bound5_SmallPairLightData2_Definitions_004
import Theorems.hex_49.hex_98.Thm_D1Bound5_PairLightAdaptivePrepared2_right_prefix_000_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared2
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 0 1 sieve rightCached rightRows = true := by
  have h001 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared2.rightCached001 PairLightAdaptivePrepared2.rightRows001 = true := by
    rfl
  have h000 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared2.rightCached000 PairLightAdaptivePrepared2.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 207
      PairLightAdaptivePrepared2.rightCached000 PairLightAdaptivePrepared2.rightRows000
      PairLightAdaptivePrepared2.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared2
end
