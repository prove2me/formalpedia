-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:43:48.452415+00:00
-- url     : https://prove2.me/submissions/4779bda1-c63d-49a5-8f75-cc5db33426a7

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_63.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999025
import Theorems.hex_77.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999026
import Theorems.hex_1e.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999027
import Theorems.hex_0e.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999028
import Theorems.hex_fc.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999029
import Theorems.hex_e4.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999030
import Theorems.hex_24.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999031
import Theorems.hex_ba.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999032
import Theorems.hex_cb.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999033
import Theorems.hex_f2.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999034
import Theorems.hex_3a.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999035
import Theorems.hex_d5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999036
import Theorems.hex_44.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999037
import Theorems.hex_e9.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999038
import Theorems.hex_f4.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999039
import Theorems.hex_35.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999040
import Theorems.hex_fd.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999041
import Theorems.hex_ba.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999042
import Theorems.hex_d0.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999043
import Theorems.hex_a5.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999044
import Theorems.hex_0e.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999045
import Theorems.hex_7d.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999046
import Theorems.hex_9c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999047
import Theorems.hex_09.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999048
import Theorems.hex_c9.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999049

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999025 <= b) (hhi : b < 52999050) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999026
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999025 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999027
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999026 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999028
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999027 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999029
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999028 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999030
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999029 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999031
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999030 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999032
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999031 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999033
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999032 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999034
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999033 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999035
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999034 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999036
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999035 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999037
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999036 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999038
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999037 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999039
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999038 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999040
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999039 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999041
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999040 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999042
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999041 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999043
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999042 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999044
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999043 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999045
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999044 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999046
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999045 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999047
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999046 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999048
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999047 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999049
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999048 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999049 b hb (by omega) (by omega)
