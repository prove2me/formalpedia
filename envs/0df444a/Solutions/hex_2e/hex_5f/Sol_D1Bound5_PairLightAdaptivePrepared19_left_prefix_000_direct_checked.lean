-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared19.left_prefix_000_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:22:10.561529+00:00
-- url     : https://prove2.me/submissions/4a44acd2-d0a8-4c33-b459-40dfc3947d6b

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_c9.hex_d5.Def_D1Bound5_SmallPairLightData19LeftRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
import Theorems.hex_e6.hex_e5.Thm_D1Bound5_PairLightAdaptivePrepared19_left_pilot12_part00_checked
import Theorems.hex_ae.hex_70.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part01_checked
import Theorems.hex_c5.hex_66.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part02_checked
import Theorems.hex_fd.hex_8f.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part03_checked
import Theorems.hex_b9.hex_c9.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part04_checked
import Theorems.hex_ed.hex_22.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part05_checked
import Theorems.hex_ed.hex_f0.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part06_checked
import Theorems.hex_14.hex_99.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part07_checked
import Theorems.hex_d3.hex_62.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_000_part08_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 101
      (PairLightPrepared19.leftCached.drop 0) (PairLightPrepared19.leftRows.drop 0) = true := by
  have h096 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 5
      (PairLightPrepared19.leftCached.drop 96) (PairLightPrepared19.leftRows.drop 96) = true := left_prefix_000_part08_checked
  have h084 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 17
      (PairLightPrepared19.leftCached.drop 84) (PairLightPrepared19.leftRows.drop 84) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 5
      (PairLightPrepared19.leftCached.drop 84) (PairLightPrepared19.leftRows.drop 84)
    · exact left_prefix_000_part07_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h096
  have h072 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 29
      (PairLightPrepared19.leftCached.drop 72) (PairLightPrepared19.leftRows.drop 72) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 17
      (PairLightPrepared19.leftCached.drop 72) (PairLightPrepared19.leftRows.drop 72)
    · exact left_prefix_000_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h084
  have h060 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 41
      (PairLightPrepared19.leftCached.drop 60) (PairLightPrepared19.leftRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 29
      (PairLightPrepared19.leftCached.drop 60) (PairLightPrepared19.leftRows.drop 60)
    · exact left_prefix_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h072
  have h048 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 53
      (PairLightPrepared19.leftCached.drop 48) (PairLightPrepared19.leftRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 41
      (PairLightPrepared19.leftCached.drop 48) (PairLightPrepared19.leftRows.drop 48)
    · exact left_prefix_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h060
  have h036 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 65
      (PairLightPrepared19.leftCached.drop 36) (PairLightPrepared19.leftRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 53
      (PairLightPrepared19.leftCached.drop 36) (PairLightPrepared19.leftRows.drop 36)
    · exact left_prefix_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h048
  have h024 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 77
      (PairLightPrepared19.leftCached.drop 24) (PairLightPrepared19.leftRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 65
      (PairLightPrepared19.leftCached.drop 24) (PairLightPrepared19.leftRows.drop 24)
    · exact left_prefix_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h036
  have h012 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 89
      (PairLightPrepared19.leftCached.drop 12) (PairLightPrepared19.leftRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 77
      (PairLightPrepared19.leftCached.drop 12) (PairLightPrepared19.leftRows.drop 12)
    · exact left_prefix_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h024
  have h000 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 101
      (PairLightPrepared19.leftCached.drop 0) (PairLightPrepared19.leftRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared19.sieve 12 89
      (PairLightPrepared19.leftCached.drop 0) (PairLightPrepared19.leftRows.drop 0)
    · exact left_pilot12_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h012
  exact h000
end D1Bound5.PairLightAdaptivePrepared19
end
