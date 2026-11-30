-- Prove2me | solution 1 for D1Bound5.PairLightPrepared17.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:46:05.583037+00:00
-- url     : https://prove2.me/submissions/6725ba09-3b05-4260-a401-6abe7327eb7f

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_61.hex_ee.Def_D1Bound5_SmallPairLightAdaptiveData17_Definitions
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_c0.hex_4f.Def_D1Bound5_SmallPairLightData17_Definitions_005
import Definitions.hex_da.hex_c0.Def_D1Bound5_SmallPairLightData17_Definitions_006
import Theorems.hex_6a.hex_fb.Thm_D1Bound5_PairLightAdaptivePrepared17_right_prefix_000_checked
import Theorems.hex_e7.hex_5c.Thm_D1Bound5_PairLightAdaptivePrepared17_right_prefix_001_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 0 2 sieve rightCached rightRows = true := by
  have h002 : pairLightSelectedFloorIndependentBool 0 2 sieve
      PairLightAdaptivePrepared17.rightCached002 PairLightAdaptivePrepared17.rightRows002 = true := by
    rfl
  have h001 : pairLightSelectedFloorIndependentBool 0 2 sieve
      PairLightAdaptivePrepared17.rightCached001 PairLightAdaptivePrepared17.rightRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 2 sieve 220
      PairLightAdaptivePrepared17.rightCached001 PairLightAdaptivePrepared17.rightRows001
      PairLightAdaptivePrepared17.right_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 0 2 sieve
      PairLightAdaptivePrepared17.rightCached000 PairLightAdaptivePrepared17.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 2 sieve 138
      PairLightAdaptivePrepared17.rightCached000 PairLightAdaptivePrepared17.rightRows000
      PairLightAdaptivePrepared17.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared17
end
