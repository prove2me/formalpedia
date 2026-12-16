-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:40:11.057305+00:00
-- url     : https://prove2.me/submissions/2d3e2782-09b7-4238-912b-7622f393dbe0

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_3a.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999035
import Theorems.hex_d5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999036
import Theorems.hex_44.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999037
import Theorems.hex_e9.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999038
import Theorems.hex_f4.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999039

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999035 <= b) (hhi : b < 52999040) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999036
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999035 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999037
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999036 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999038
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999037 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999039
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999038 b hb (by omega) hk3
        ·
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999039 b hb (by omega) (by omega)
