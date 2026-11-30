-- Prove2me | solution 1 for D1Bound5.PairLightPrepared4.right_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:47:52.45906+00:00
-- url     : https://prove2.me/submissions/2666be27-4b2c-4596-9af7-180a0c1fb6b3

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_42.hex_50.Def_D1Bound5_SmallPairLightAdaptiveData4_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_13.hex_2e.Def_D1Bound5_SmallPairLightData4RightRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
import Theorems.hex_83.hex_1b.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_000_checked
import Theorems.hex_bf.hex_38.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_001_checked
import Theorems.hex_73.hex_9f.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_002_checked
import Theorems.hex_21.hex_f8.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_checked
import Theorems.hex_b9.hex_d5.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_004_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared4
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 0 1 sieve rightCached rightRows = true := by
  have h005 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached005 PairLightAdaptivePrepared4.rightRows005 = true := by
    rfl
  have h004 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached004 PairLightAdaptivePrepared4.rightRows004 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 191
      PairLightAdaptivePrepared4.rightCached004 PairLightAdaptivePrepared4.rightRows004
      PairLightAdaptivePrepared4.right_prefix_004_checked h005
  have h003 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached003 PairLightAdaptivePrepared4.rightRows003 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 150
      PairLightAdaptivePrepared4.rightCached003 PairLightAdaptivePrepared4.rightRows003
      PairLightAdaptivePrepared4.right_prefix_003_checked h004
  have h002 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached002 PairLightAdaptivePrepared4.rightRows002 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 102
      PairLightAdaptivePrepared4.rightCached002 PairLightAdaptivePrepared4.rightRows002
      PairLightAdaptivePrepared4.right_prefix_002_checked h003
  have h001 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached001 PairLightAdaptivePrepared4.rightRows001 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 82
      PairLightAdaptivePrepared4.rightCached001 PairLightAdaptivePrepared4.rightRows001
      PairLightAdaptivePrepared4.right_prefix_001_checked h002
  have h000 : pairLightSelectedFloorIndependentBool 0 1 sieve
      PairLightAdaptivePrepared4.rightCached000 PairLightAdaptivePrepared4.rightRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 1 sieve 71
      PairLightAdaptivePrepared4.rightCached000 PairLightAdaptivePrepared4.rightRows000
      PairLightAdaptivePrepared4.right_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared4
end
