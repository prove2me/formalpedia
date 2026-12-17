-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s66
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T17:09:26.046028+00:00
-- url     : https://prove2.me/submissions/a3af1094-796d-4ba7-8d15-6a0b849111e6

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_74.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1626
import Theorems.hex_30.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1627
import Theorems.hex_66.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1628
import Theorems.hex_c1.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1629
import Theorems.hex_c7.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1630
import Theorems.hex_08.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1631
import Theorems.hex_26.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1632
import Theorems.hex_bd.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1633
import Theorems.hex_7f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1634
import Theorems.hex_fe.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1635
import Theorems.hex_0c.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1636
import Theorems.hex_e0.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1637
import Theorems.hex_4d.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1638
import Theorems.hex_70.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1639
import Theorems.hex_d5.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1640
import Theorems.hex_a8.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1641
import Theorems.hex_9e.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1642
import Theorems.hex_9f.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1643
import Theorems.hex_88.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1644
import Theorems.hex_da.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1645
import Theorems.hex_34.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1646
import Theorems.hex_84.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1647
import Theorems.hex_b5.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1648
import Theorems.hex_64.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1649
import Theorems.hex_94.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1650

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52672500 <= b) (hhi : b < 52673000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52672520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1626 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52672540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1627 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52672560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1628 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52672580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1629 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52672600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1630 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52672620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1631 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52672640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1632 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52672660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1633 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52672680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1634 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52672700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1635 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52672720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1636 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52672740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1637 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52672760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1638 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52672780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1639 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52672800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1640 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52672820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1641 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52672840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1642 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52672860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1643 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52672880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1644 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52672900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1645 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52672920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1646 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52672940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1647 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52672960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1648 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52672980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1649 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1650 b hb (by omega) (by omega)
