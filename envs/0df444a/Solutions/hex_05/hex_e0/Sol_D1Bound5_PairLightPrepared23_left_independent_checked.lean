-- Prove2me | solution 1 for D1Bound5.PairLightPrepared23.left_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:52:44.577011+00:00
-- url     : https://prove2.me/submissions/5e67348d-4ccb-4157-9adf-b57855cb8875

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_27.hex_03.Def_D1Bound5_SmallPairLightAdaptiveData23_Definitions
import Definitions.hex_b8.hex_c2.Def_D1Bound5_SmallPairLightData23LeftCached_Definitions
import Definitions.hex_34.hex_c7.Def_D1Bound5_SmallPairLightData23LeftRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
import Theorems.hex_06.hex_6b.Thm_D1Bound5_PairLightAdaptivePrepared23_left_prefix_000_checked
import Theorems.hex_71.hex_a9.Thm_D1Bound5_PairLightAdaptivePrepared23_left_prefix_001_checked
import Theorems.hex_90.hex_d0.Thm_D1Bound5_PairLightAdaptivePrepared23_left_prefix_002_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 1 sieve leftCached leftRows = true := by
  have h003 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared23.leftCached003 PairLightAdaptivePrepared23.leftRows003 = true := by
    rfl
  have h002 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared23.leftCached002 PairLightAdaptivePrepared23.leftRows002 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 270
      PairLightAdaptivePrepared23.leftCached002 PairLightAdaptivePrepared23.leftRows002
      PairLightAdaptivePrepared23.left_prefix_002_checked h003
  have h001 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared23.leftCached001 PairLightAdaptivePrepared23.leftRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 121
      PairLightAdaptivePrepared23.leftCached001 PairLightAdaptivePrepared23.leftRows001
      PairLightAdaptivePrepared23.left_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared23.leftCached000 PairLightAdaptivePrepared23.leftRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 91
      PairLightAdaptivePrepared23.leftCached000 PairLightAdaptivePrepared23.leftRows000
      PairLightAdaptivePrepared23.left_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared23
end
