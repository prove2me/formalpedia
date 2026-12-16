-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_4
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:49:59.259397+00:00
-- url     : https://prove2.me/submissions/d32e8fa3-3a99-42aa-86f6-be3c0f6c31b3

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d3.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999100
import Theorems.hex_e2.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999101
import Theorems.hex_4c.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999102
import Theorems.hex_6a.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999103
import Theorems.hex_05.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999104
import Theorems.hex_3b.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999105
import Theorems.hex_36.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999106
import Theorems.hex_9f.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999107
import Theorems.hex_99.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999108
import Theorems.hex_e8.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999109
import Theorems.hex_ea.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999110
import Theorems.hex_7c.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999111
import Theorems.hex_b4.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999112
import Theorems.hex_a4.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999113
import Theorems.hex_97.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999114
import Theorems.hex_a7.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999115
import Theorems.hex_dd.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999116
import Theorems.hex_e6.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999117
import Theorems.hex_b2.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999118
import Theorems.hex_f1.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999119
import Theorems.hex_44.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999120
import Theorems.hex_32.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999121
import Theorems.hex_62.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999122
import Theorems.hex_8d.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999123
import Theorems.hex_73.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999124

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999100 <= b) (hhi : b < 52999125) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999101
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999100 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999102
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999101 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999103
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999102 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999104
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999103 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999105
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999104 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999106
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999105 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999107
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999106 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999108
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999107 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999109
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999108 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999110
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999109 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999111
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999110 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999112
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999111 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999113
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999112 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999114
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999113 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999115
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999114 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999116
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999115 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999117
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999116 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999118
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999117 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999119
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999118 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999120
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999119 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999121
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999120 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999122
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999121 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999123
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999122 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999124
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999123 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999124 b hb (by omega) (by omega)
