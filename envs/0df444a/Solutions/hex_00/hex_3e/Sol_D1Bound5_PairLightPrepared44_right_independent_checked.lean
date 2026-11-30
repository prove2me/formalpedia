-- Prove2me | solution 1 for D1Bound5.PairLightPrepared44.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:40:41.754167+00:00
-- url     : https://prove2.me/submissions/40f3fd5d-a402-4772-ac14-e201907e0445

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_e9.hex_32.Def_D1Bound5_SmallPairLightAdaptiveData44_Definitions
import Definitions.hex_88.hex_59.Def_D1Bound5_SmallPairLightData44_Definitions_001
import Definitions.hex_be.hex_65.Def_D1Bound5_SmallPairLightData44_Definitions_004
import Theorems.hex_88.hex_99.Thm_D1Bound5_PairLightAdaptivePrepared44_right_prefix_000_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared44
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 4 sieve rightCached rightRows = true := by
  have h001 : pairLightSelectedFloorIndependentBool 1 4 sieve
      PairLightAdaptivePrepared44.rightCached001 PairLightAdaptivePrepared44.rightRows001 = true := by
    rfl
  have h000 : pairLightSelectedFloorIndependentBool 1 4 sieve
      PairLightAdaptivePrepared44.rightCached000 PairLightAdaptivePrepared44.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 4 sieve 220
      PairLightAdaptivePrepared44.rightCached000 PairLightAdaptivePrepared44.rightRows000
      PairLightAdaptivePrepared44.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared44
end
