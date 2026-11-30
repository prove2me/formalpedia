-- Prove2me | solution 1 for D1Bound5.PairLightPrepared1.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:41:37.308311+00:00
-- url     : https://prove2.me/submissions/18a89802-11a8-4cd8-86d0-8178a7c52a6c

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7d.hex_d3.Def_D1Bound5_SmallPairLightAdaptiveData1_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_00.hex_67.Def_D1Bound5_SmallPairLightData1RightRows_Definitions
import Definitions.hex_87.hex_a8.Def_D1Bound5_SmallPairLightData1Right_Definitions_002
import Theorems.hex_1a.hex_a3.Thm_D1Bound5_PairLightAdaptivePrepared1_right_prefix_000_checked
import Theorems.hex_44.hex_83.Thm_D1Bound5_PairLightAdaptivePrepared1_right_prefix_001_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 0 1 sieve rightCached rightRows = true := by
  have h002 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared1.rightCached002 PairLightAdaptivePrepared1.rightRows002 = true := by
    rfl
  have h001 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared1.rightCached001 PairLightAdaptivePrepared1.rightRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 220
      PairLightAdaptivePrepared1.rightCached001 PairLightAdaptivePrepared1.rightRows001
      PairLightAdaptivePrepared1.right_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared1.rightCached000 PairLightAdaptivePrepared1.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 138
      PairLightAdaptivePrepared1.rightCached000 PairLightAdaptivePrepared1.rightRows000
      PairLightAdaptivePrepared1.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared1
end
