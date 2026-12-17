-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s59
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T17:32:38.414759+00:00
-- url     : https://prove2.me/submissions/2b6e307e-2ff5-47ea-a4c7-412d84cd2f01
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_1b.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1486
import Theorems.hex_a8.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1487
import Theorems.hex_68.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1488
import Theorems.hex_75.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1489
import Theorems.hex_ca.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1490
import Theorems.hex_19.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1491
import Theorems.hex_a8.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1492
import Theorems.hex_44.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1493
import Theorems.hex_81.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1494
import Theorems.hex_b2.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1495
import Theorems.hex_02.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1496
import Theorems.hex_16.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1497
import Theorems.hex_51.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1498
import Theorems.hex_7a.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1499
import Theorems.hex_11.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1500
import Theorems.hex_dd.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1501
import Theorems.hex_f3.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1502
import Theorems.hex_c3.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1503
import Theorems.hex_c6.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1504
import Theorems.hex_4e.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1505
import Theorems.hex_49.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1506
import Theorems.hex_fe.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1507
import Theorems.hex_fb.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1508
import Theorems.hex_6c.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1509
import Theorems.hex_17.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1510

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52909000 <= b) (hhi : b < 52909500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52909020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1486 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52909040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1487 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52909060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1488 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52909080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1489 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52909100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1490 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52909120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1491 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52909140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1492 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52909160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1493 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52909180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1494 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52909200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1495 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52909220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1496 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52909240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1497 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52909260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1498 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52909280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1499 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52909300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1500 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52909320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1501 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52909340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1502 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52909360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1503 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52909380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1504 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52909400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1505 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52909420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1506 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52909440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1507 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52909460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1508 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52909480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1509 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1510 b hb (by omega) (by omega)
