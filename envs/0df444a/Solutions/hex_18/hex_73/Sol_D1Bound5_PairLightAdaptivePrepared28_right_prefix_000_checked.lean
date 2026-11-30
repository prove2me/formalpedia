-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared28.right_prefix_000_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:24:19.522249+00:00
-- url     : https://prove2.me/submissions/4c37b978-db1d-4e0b-850d-90c62e55dfb9

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ac.hex_4d.Def_D1Bound5_SmallPairLightAdaptiveData28_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_b6.hex_d1.Def_D1Bound5_SmallPairLightData28RightRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions
import Theorems.hex_15.hex_bb.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part00_checked
import Theorems.hex_f9.hex_a2.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part01_checked
import Theorems.hex_e9.hex_fd.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part02_checked
import Theorems.hex_c6.hex_12.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part03_checked
import Theorems.hex_3e.hex_78.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part04_checked
import Theorems.hex_ae.hex_a6.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part05_checked
import Theorems.hex_83.hex_ae.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_000_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 82
      rightCached000 rightRows000 = true := by
  have h0072 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 10
      (PairLightPrepared28.rightCached.drop 72) (PairLightPrepared28.rightRows.drop 72) = true := right_parallel_000_part06_checked
  have h0060 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 22
      (PairLightPrepared28.rightCached.drop 60) (PairLightPrepared28.rightRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 10
      (PairLightPrepared28.rightCached.drop 60) (PairLightPrepared28.rightRows.drop 60)
    · exact right_parallel_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0072
  have h0048 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 34
      (PairLightPrepared28.rightCached.drop 48) (PairLightPrepared28.rightRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 22
      (PairLightPrepared28.rightCached.drop 48) (PairLightPrepared28.rightRows.drop 48)
    · exact right_parallel_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0060
  have h0036 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 46
      (PairLightPrepared28.rightCached.drop 36) (PairLightPrepared28.rightRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 34
      (PairLightPrepared28.rightCached.drop 36) (PairLightPrepared28.rightRows.drop 36)
    · exact right_parallel_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0048
  have h0024 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 58
      (PairLightPrepared28.rightCached.drop 24) (PairLightPrepared28.rightRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 46
      (PairLightPrepared28.rightCached.drop 24) (PairLightPrepared28.rightRows.drop 24)
    · exact right_parallel_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0036
  have h0012 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 70
      (PairLightPrepared28.rightCached.drop 12) (PairLightPrepared28.rightRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 58
      (PairLightPrepared28.rightCached.drop 12) (PairLightPrepared28.rightRows.drop 12)
    · exact right_parallel_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0024
  have h0000 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 82
      (PairLightPrepared28.rightCached.drop 0) (PairLightPrepared28.rightRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared28.sieve 12 70
      (PairLightPrepared28.rightCached.drop 0) (PairLightPrepared28.rightRows.drop 0)
    · exact right_parallel_000_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0012
  exact h0000

end D1Bound5.PairLightAdaptivePrepared28
end
