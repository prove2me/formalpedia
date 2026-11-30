-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared28.right_prefix_002_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:24:16.815292+00:00
-- url     : https://prove2.me/submissions/41bfeb3e-d4a6-4ff7-b062-7532f275d093

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ac.hex_4d.Def_D1Bound5_SmallPairLightAdaptiveData28_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_b6.hex_d1.Def_D1Bound5_SmallPairLightData28RightRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions
import Theorems.hex_3e.hex_e7.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part00_checked
import Theorems.hex_d2.hex_bb.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part01_checked
import Theorems.hex_63.hex_66.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part02_checked
import Theorems.hex_a6.hex_9c.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part03_checked
import Theorems.hex_37.hex_52.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part04_checked
import Theorems.hex_5f.hex_83.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part05_checked
import Theorems.hex_b1.hex_94.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part06_checked
import Theorems.hex_2c.hex_af.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part07_checked
import Theorems.hex_f4.hex_5a.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part08_checked
import Theorems.hex_de.hex_4e.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part09_checked
import Theorems.hex_18.hex_24.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part10_checked
import Theorems.hex_63.hex_55.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part11_checked
import Theorems.hex_21.hex_e9.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part12_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 151
      rightCached002 rightRows002 = true := by
  have h0328 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 7
      (PairLightPrepared28.rightCached.drop 328) (PairLightPrepared28.rightRows.drop 328) = true := right_parallel_002_part12_checked
  have h0316 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 19
      (PairLightPrepared28.rightCached.drop 316) (PairLightPrepared28.rightRows.drop 316) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 7
      (PairLightPrepared28.rightCached.drop 316) (PairLightPrepared28.rightRows.drop 316)
    · exact right_parallel_002_part11_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0328
  have h0304 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 31
      (PairLightPrepared28.rightCached.drop 304) (PairLightPrepared28.rightRows.drop 304) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 19
      (PairLightPrepared28.rightCached.drop 304) (PairLightPrepared28.rightRows.drop 304)
    · exact right_parallel_002_part10_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0316
  have h0292 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 43
      (PairLightPrepared28.rightCached.drop 292) (PairLightPrepared28.rightRows.drop 292) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 31
      (PairLightPrepared28.rightCached.drop 292) (PairLightPrepared28.rightRows.drop 292)
    · exact right_parallel_002_part09_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0304
  have h0280 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 55
      (PairLightPrepared28.rightCached.drop 280) (PairLightPrepared28.rightRows.drop 280) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 43
      (PairLightPrepared28.rightCached.drop 280) (PairLightPrepared28.rightRows.drop 280)
    · exact right_parallel_002_part08_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0292
  have h0268 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 67
      (PairLightPrepared28.rightCached.drop 268) (PairLightPrepared28.rightRows.drop 268) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 55
      (PairLightPrepared28.rightCached.drop 268) (PairLightPrepared28.rightRows.drop 268)
    · exact right_parallel_002_part07_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0280
  have h0256 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 79
      (PairLightPrepared28.rightCached.drop 256) (PairLightPrepared28.rightRows.drop 256) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 67
      (PairLightPrepared28.rightCached.drop 256) (PairLightPrepared28.rightRows.drop 256)
    · exact right_parallel_002_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0268
  have h0244 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 91
      (PairLightPrepared28.rightCached.drop 244) (PairLightPrepared28.rightRows.drop 244) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 79
      (PairLightPrepared28.rightCached.drop 244) (PairLightPrepared28.rightRows.drop 244)
    · exact right_parallel_002_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0256
  have h0232 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 103
      (PairLightPrepared28.rightCached.drop 232) (PairLightPrepared28.rightRows.drop 232) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 91
      (PairLightPrepared28.rightCached.drop 232) (PairLightPrepared28.rightRows.drop 232)
    · exact right_parallel_002_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0244
  have h0220 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 115
      (PairLightPrepared28.rightCached.drop 220) (PairLightPrepared28.rightRows.drop 220) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 103
      (PairLightPrepared28.rightCached.drop 220) (PairLightPrepared28.rightRows.drop 220)
    · exact right_parallel_002_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0232
  have h0208 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 127
      (PairLightPrepared28.rightCached.drop 208) (PairLightPrepared28.rightRows.drop 208) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 115
      (PairLightPrepared28.rightCached.drop 208) (PairLightPrepared28.rightRows.drop 208)
    · exact right_parallel_002_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0220
  have h0196 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 139
      (PairLightPrepared28.rightCached.drop 196) (PairLightPrepared28.rightRows.drop 196) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 127
      (PairLightPrepared28.rightCached.drop 196) (PairLightPrepared28.rightRows.drop 196)
    · exact right_parallel_002_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0208
  have h0184 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 151
      (PairLightPrepared28.rightCached.drop 184) (PairLightPrepared28.rightRows.drop 184) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 139
      (PairLightPrepared28.rightCached.drop 184) (PairLightPrepared28.rightRows.drop 184)
    · exact right_parallel_002_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0196
  exact h0184

end D1Bound5.PairLightAdaptivePrepared28
end
