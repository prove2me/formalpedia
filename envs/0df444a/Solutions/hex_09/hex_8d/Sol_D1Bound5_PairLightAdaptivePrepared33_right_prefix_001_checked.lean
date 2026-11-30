-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared33.right_prefix_001_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:23:20.954179+00:00
-- url     : https://prove2.me/submissions/4aae08cd-baf3-4db7-a0e1-879126d2fc0a

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d8.hex_85.Def_D1Bound5_SmallPairLightAdaptiveData33_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Theorems.hex_c4.hex_72.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_001_part00_checked
import Theorems.hex_82.hex_44.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_001_part01_checked
import Theorems.hex_98.hex_3f.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_001_part02_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared33
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Heads 138 through 357; every head retains its entire tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared33.sieve 220
      rightCached001 rightRows001 = true := by
  have h127 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared33.sieve 93
      (rightCached001.drop 127) (rightRows001.drop 127) = true := right_prefix_001_part02_checked
  have h051 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared33.sieve 169
      (rightCached001.drop 51) (rightRows001.drop 51) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared33.sieve 76 93
      (rightCached001.drop 51) (rightRows001.drop 51)
    · exact right_prefix_001_part01_checked
    · simpa only [List.drop_drop] using h127
  have h000 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared33.sieve 220
      (rightCached001.drop 0) (rightRows001.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared33.sieve 51 169
      (rightCached001.drop 0) (rightRows001.drop 0)
    · exact right_prefix_001_part00_checked
    · simpa only [List.drop_drop] using h051
  simpa only [List.drop_zero] using h000

end D1Bound5.PairLightAdaptivePrepared33
end
