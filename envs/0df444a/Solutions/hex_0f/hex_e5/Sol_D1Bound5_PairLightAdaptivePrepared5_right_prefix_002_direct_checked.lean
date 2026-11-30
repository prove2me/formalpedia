-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared5.right_prefix_002_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:32:05.712333+00:00
-- url     : https://prove2.me/submissions/8300c9b1-5782-42eb-abd2-11ad94ec99e6

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_6b.hex_24.Def_D1Bound5_SmallPairLightData5RightRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
import Theorems.hex_63.hex_8a.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part00_checked
import Theorems.hex_e7.hex_4b.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part01_checked
import Theorems.hex_2f.hex_06.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part02_checked
import Theorems.hex_29.hex_ab.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part03_checked
import Theorems.hex_44.hex_ad.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part04_checked
import Theorems.hex_aa.hex_18.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part05_checked
import Theorems.hex_c4.hex_fc.Thm_D1Bound5_PairLightAdaptivePrepared5_right_prefix_002_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 158
      (PairLightPrepared5.rightCached.drop 272) (PairLightPrepared5.rightRows.drop 272) = true := by
  have h416 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 14
      (PairLightPrepared5.rightCached.drop 416) (PairLightPrepared5.rightRows.drop 416) = true := right_prefix_002_part06_checked
  have h392 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 38
      (PairLightPrepared5.rightCached.drop 392) (PairLightPrepared5.rightRows.drop 392) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 14
      (PairLightPrepared5.rightCached.drop 392) (PairLightPrepared5.rightRows.drop 392)
    · exact right_prefix_002_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h416
  have h368 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 62
      (PairLightPrepared5.rightCached.drop 368) (PairLightPrepared5.rightRows.drop 368) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 38
      (PairLightPrepared5.rightCached.drop 368) (PairLightPrepared5.rightRows.drop 368)
    · exact right_prefix_002_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h392
  have h344 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 86
      (PairLightPrepared5.rightCached.drop 344) (PairLightPrepared5.rightRows.drop 344) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 62
      (PairLightPrepared5.rightCached.drop 344) (PairLightPrepared5.rightRows.drop 344)
    · exact right_prefix_002_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h368
  have h320 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 110
      (PairLightPrepared5.rightCached.drop 320) (PairLightPrepared5.rightRows.drop 320) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 86
      (PairLightPrepared5.rightCached.drop 320) (PairLightPrepared5.rightRows.drop 320)
    · exact right_prefix_002_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h344
  have h296 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 134
      (PairLightPrepared5.rightCached.drop 296) (PairLightPrepared5.rightRows.drop 296) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 110
      (PairLightPrepared5.rightCached.drop 296) (PairLightPrepared5.rightRows.drop 296)
    · exact right_prefix_002_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h320
  have h272 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 158
      (PairLightPrepared5.rightCached.drop 272) (PairLightPrepared5.rightRows.drop 272) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared5.sieve 24 134
      (PairLightPrepared5.rightCached.drop 272) (PairLightPrepared5.rightRows.drop 272)
    · exact right_prefix_002_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h296
  exact h272
end D1Bound5.PairLightAdaptivePrepared5
end
