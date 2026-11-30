-- Prove2me | solution 1 for D1Bound5.PairLightPrepared25.left_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:54:13.095297+00:00
-- url     : https://prove2.me/submissions/55e8a596-0643-4800-9221-44917aa44544

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d3.hex_81.Def_D1Bound5_SmallPairLightAdaptiveData25_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001
import Definitions.hex_01.hex_e5.Def_D1Bound5_SmallPairLightData25Left_Definitions_002
import Definitions.hex_f7.hex_b0.Def_D1Bound5_SmallPairLightData25Left_Definitions_003
import Theorems.hex_ce.hex_ff.Thm_D1Bound5_PairLightAdaptivePrepared25_left_prefix_000_checked
import Theorems.hex_a7.hex_ad.Thm_D1Bound5_PairLightAdaptivePrepared25_left_prefix_001_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 1 sieve leftCached leftRows = true := by
  have h002 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared25.leftCached002 PairLightAdaptivePrepared25.leftRows002 = true := by
    rfl
  have h001 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared25.leftCached001 PairLightAdaptivePrepared25.leftRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 254
      PairLightAdaptivePrepared25.leftCached001 PairLightAdaptivePrepared25.leftRows001
      PairLightAdaptivePrepared25.left_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared25.leftCached000 PairLightAdaptivePrepared25.leftRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 126
      PairLightAdaptivePrepared25.leftCached000 PairLightAdaptivePrepared25.leftRows000
      PairLightAdaptivePrepared25.left_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared25
end
