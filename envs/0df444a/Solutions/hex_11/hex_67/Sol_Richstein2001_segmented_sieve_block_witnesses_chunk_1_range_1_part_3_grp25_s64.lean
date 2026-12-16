-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s64
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T08:33:58.388349+00:00
-- url     : https://prove2.me/submissions/84f8807a-61d6-42e1-862f-0982a6d6fbbb

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8d.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1576
import Theorems.hex_e7.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1577
import Theorems.hex_25.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1578
import Theorems.hex_0f.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1579
import Theorems.hex_66.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1580
import Theorems.hex_4d.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1581
import Theorems.hex_a9.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1582
import Theorems.hex_3a.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1583
import Theorems.hex_de.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1584
import Theorems.hex_60.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1585
import Theorems.hex_55.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1586
import Theorems.hex_b9.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1587
import Theorems.hex_c6.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1588
import Theorems.hex_38.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1589
import Theorems.hex_c8.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1590
import Theorems.hex_98.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1591
import Theorems.hex_0b.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1592
import Theorems.hex_54.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1593
import Theorems.hex_e6.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1594
import Theorems.hex_6b.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1595
import Theorems.hex_68.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1596
import Theorems.hex_41.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1597
import Theorems.hex_71.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1598
import Theorems.hex_51.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1599
import Theorems.hex_c5.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s64` (blocks [52991500, 52992000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52991500 <= b) (hhi : b < 52992000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52991760 with h12 | h12
  · rcases Nat.lt_or_ge b 52991640 with h6 | h6
    · rcases Nat.lt_or_ge b 52991580 with h3 | h3
      · rcases Nat.lt_or_ge b 52991540 with h1 | h1
        · rcases Nat.lt_or_ge b 52991520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1576 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1577 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52991560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1578 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1579 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52991620 with h5 | h5
        · rcases Nat.lt_or_ge b 52991600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1580 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1581 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1582 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52991700 with h9 | h9
      · rcases Nat.lt_or_ge b 52991680 with h8 | h8
        · rcases Nat.lt_or_ge b 52991660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1583 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1584 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1585 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52991740 with h11 | h11
        · rcases Nat.lt_or_ge b 52991720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1586 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1587 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1588 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52991880 with h18 | h18
    · rcases Nat.lt_or_ge b 52991820 with h15 | h15
      · rcases Nat.lt_or_ge b 52991800 with h14 | h14
        · rcases Nat.lt_or_ge b 52991780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1589 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1590 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1591 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52991860 with h17 | h17
        · rcases Nat.lt_or_ge b 52991840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1592 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1593 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1594 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52991940 with h21 | h21
      · rcases Nat.lt_or_ge b 52991920 with h20 | h20
        · rcases Nat.lt_or_ge b 52991900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1595 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1596 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1597 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52991980 with h23 | h23
        · rcases Nat.lt_or_ge b 52991960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1598 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1599 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1600 b hb (by omega) (by omega)
