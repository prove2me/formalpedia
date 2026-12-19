-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s64
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T04:44:40.609532+00:00
-- url     : https://prove2.me/submissions/23050833-b332-4ac3-9cbf-df76c2abc923

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b5.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1576
import Theorems.hex_83.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1577
import Theorems.hex_57.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1578
import Theorems.hex_80.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1579
import Theorems.hex_cd.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1580
import Theorems.hex_74.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1581
import Theorems.hex_74.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1582
import Theorems.hex_8d.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1583
import Theorems.hex_ed.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1584
import Theorems.hex_b5.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1585
import Theorems.hex_43.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1586
import Theorems.hex_27.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1587
import Theorems.hex_63.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1588
import Theorems.hex_43.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1589
import Theorems.hex_11.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1590
import Theorems.hex_2a.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1591
import Theorems.hex_e6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1592
import Theorems.hex_96.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1593
import Theorems.hex_5e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1594
import Theorems.hex_2b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1595
import Theorems.hex_2b.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1596
import Theorems.hex_1d.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1597
import Theorems.hex_e3.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1598
import Theorems.hex_45.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1599
import Theorems.hex_78.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s64` (blocks [53151500, 53152000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53151500 <= b) (hhi : b < 53152000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53151760 with h12 | h12
  · rcases Nat.lt_or_ge b 53151640 with h6 | h6
    · rcases Nat.lt_or_ge b 53151580 with h3 | h3
      · rcases Nat.lt_or_ge b 53151540 with h1 | h1
        · rcases Nat.lt_or_ge b 53151520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1576 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1577 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53151560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1578 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1579 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151620 with h5 | h5
        · rcases Nat.lt_or_ge b 53151600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1580 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1581 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1582 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53151700 with h9 | h9
      · rcases Nat.lt_or_ge b 53151680 with h8 | h8
        · rcases Nat.lt_or_ge b 53151660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1583 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1584 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1585 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151740 with h11 | h11
        · rcases Nat.lt_or_ge b 53151720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1586 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1587 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1588 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53151880 with h18 | h18
    · rcases Nat.lt_or_ge b 53151820 with h15 | h15
      · rcases Nat.lt_or_ge b 53151800 with h14 | h14
        · rcases Nat.lt_or_ge b 53151780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1589 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1590 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1591 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151860 with h17 | h17
        · rcases Nat.lt_or_ge b 53151840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1592 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1593 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1594 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53151940 with h21 | h21
      · rcases Nat.lt_or_ge b 53151920 with h20 | h20
        · rcases Nat.lt_or_ge b 53151900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1595 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1596 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1597 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151980 with h23 | h23
        · rcases Nat.lt_or_ge b 53151960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1598 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1599 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1600 b hb (by omega) (by omega)
