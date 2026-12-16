-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:50:27.409339+00:00
-- url     : https://prove2.me/submissions/e8d02329-cb1d-4fd9-9c35-3215e9a38bd3

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_70.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999050
import Theorems.hex_ea.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999051
import Theorems.hex_98.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999052
import Theorems.hex_e3.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999053
import Theorems.hex_12.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999054
import Theorems.hex_c6.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999055
import Theorems.hex_05.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999056
import Theorems.hex_eb.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999057
import Theorems.hex_0f.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999058
import Theorems.hex_01.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999059
import Theorems.hex_b3.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999060
import Theorems.hex_3c.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999061
import Theorems.hex_48.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999062
import Theorems.hex_dc.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999063
import Theorems.hex_eb.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999064
import Theorems.hex_79.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999065
import Theorems.hex_97.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999066
import Theorems.hex_d3.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999067
import Theorems.hex_24.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999068
import Theorems.hex_6d.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999069
import Theorems.hex_03.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999070
import Theorems.hex_59.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999071
import Theorems.hex_b0.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999072
import Theorems.hex_70.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999073
import Theorems.hex_54.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999074

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999050 <= b) (hhi : b < 52999075) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999051
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999050 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999052
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999051 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999053
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999052 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999054
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999053 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999055
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999054 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999056
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999055 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999057
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999056 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999058
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999057 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999059
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999058 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999060
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999059 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999061
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999060 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999062
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999061 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999063
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999062 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999064
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999063 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999065
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999064 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999066
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999065 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999067
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999066 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999068
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999067 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999069
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999068 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999070
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999069 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999071
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999070 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999072
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999071 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999073
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999072 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999074
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999073 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999074 b hb (by omega) (by omega)
