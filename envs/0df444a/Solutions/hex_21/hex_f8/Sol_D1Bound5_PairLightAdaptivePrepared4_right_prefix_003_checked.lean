-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared4.right_prefix_003_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:32:02.171004+00:00
-- url     : https://prove2.me/submissions/def01c29-5f5d-4a20-930b-b2722171a126

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_42.hex_50.Def_D1Bound5_SmallPairLightAdaptiveData4_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_13.hex_2e.Def_D1Bound5_SmallPairLightData4RightRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
import Theorems.hex_d7.hex_ff.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part00_checked
import Theorems.hex_b8.hex_9f.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part01_checked
import Theorems.hex_c0.hex_1c.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part02_checked
import Theorems.hex_16.hex_8c.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part03_checked
import Theorems.hex_5c.hex_ab.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part04_checked
import Theorems.hex_44.hex_3a.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part05_checked
import Theorems.hex_1e.hex_30.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_003_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 150
      rightCached003 rightRows003 = true := by
  have h0402 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 3
      (PairLightPrepared4.rightCached.drop 402) (PairLightPrepared4.rightRows.drop 402) = true := right_prefix_003_part06_checked
  have h0371 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 34
      (PairLightPrepared4.rightCached.drop 371) (PairLightPrepared4.rightRows.drop 371) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 31 3
      (PairLightPrepared4.rightCached.drop 371) (PairLightPrepared4.rightRows.drop 371)
    · exact right_prefix_003_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0402
  have h0344 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 61
      (PairLightPrepared4.rightCached.drop 344) (PairLightPrepared4.rightRows.drop 344) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 27 34
      (PairLightPrepared4.rightCached.drop 344) (PairLightPrepared4.rightRows.drop 344)
    · exact right_prefix_003_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0371
  have h0319 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 86
      (PairLightPrepared4.rightCached.drop 319) (PairLightPrepared4.rightRows.drop 319) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 25 61
      (PairLightPrepared4.rightCached.drop 319) (PairLightPrepared4.rightRows.drop 319)
    · exact right_prefix_003_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0344
  have h0296 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 109
      (PairLightPrepared4.rightCached.drop 296) (PairLightPrepared4.rightRows.drop 296) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 23 86
      (PairLightPrepared4.rightCached.drop 296) (PairLightPrepared4.rightRows.drop 296)
    · exact right_prefix_003_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0319
  have h0275 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 130
      (PairLightPrepared4.rightCached.drop 275) (PairLightPrepared4.rightRows.drop 275) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 21 109
      (PairLightPrepared4.rightCached.drop 275) (PairLightPrepared4.rightRows.drop 275)
    · exact right_prefix_003_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0296
  have h0255 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 150
      (PairLightPrepared4.rightCached.drop 255) (PairLightPrepared4.rightRows.drop 255) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 20 130
      (PairLightPrepared4.rightCached.drop 255) (PairLightPrepared4.rightRows.drop 255)
    · exact right_prefix_003_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0275
  simpa only [rightCached000, rightRows000, rightCached001, rightRows001, rightCached002, rightRows002, rightCached003, rightRows003, List.drop_drop, Nat.reduceAdd, List.drop_zero] using h0255

end D1Bound5.PairLightAdaptivePrepared4
end
