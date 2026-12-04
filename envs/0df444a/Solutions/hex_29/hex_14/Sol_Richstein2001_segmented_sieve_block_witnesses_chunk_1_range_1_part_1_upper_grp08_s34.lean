-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_s34
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-03T17:00:30.105554+00:00
-- url     : https://prove2.me/submissions/09155b05-60f7-47d1-84ec-0f652b6fff9e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e4.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1651
import Theorems.hex_26.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1652
import Theorems.hex_c6.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1653
import Theorems.hex_a4.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1654
import Theorems.hex_b9.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1655
import Theorems.hex_78.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1656
import Theorems.hex_8e.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1657
import Theorems.hex_8c.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1658
import Theorems.hex_06.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1659
import Theorems.hex_12.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1660
import Theorems.hex_3b.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1661
import Theorems.hex_cc.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1662
import Theorems.hex_d4.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1663
import Theorems.hex_33.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1664
import Theorems.hex_67.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1665
import Theorems.hex_77.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1666
import Theorems.hex_b5.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1667
import Theorems.hex_04.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1668
import Theorems.hex_cb.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1669
import Theorems.hex_96.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1670
import Theorems.hex_e1.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1671
import Theorems.hex_49.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1672
import Theorems.hex_75.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1673
import Theorems.hex_3a.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1674
import Theorems.hex_3a.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1675
import Theorems.hex_a9.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1676
import Theorems.hex_33.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1677
import Theorems.hex_16.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1678
import Theorems.hex_99.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1679
import Theorems.hex_e4.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1680
import Theorems.hex_df.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1681
import Theorems.hex_3f.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1682
import Theorems.hex_1d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1683
import Theorems.hex_33.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1684
import Theorems.hex_f1.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1685
import Theorems.hex_e4.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1686
import Theorems.hex_b7.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1687
import Theorems.hex_e8.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1688
import Theorems.hex_ec.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1689
import Theorems.hex_4b.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1690
import Theorems.hex_2c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1691
import Theorems.hex_66.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1692
import Theorems.hex_02.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1693
import Theorems.hex_8d.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1694
import Theorems.hex_c8.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1695
import Theorems.hex_f2.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1696
import Theorems.hex_9a.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1697
import Theorems.hex_53.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1698
import Theorems.hex_b1.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1699
import Theorems.hex_5e.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_s34` (blocks [50373000, 50373500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50373000 <= b) (hhi : b < 50373500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50373250 with h24 | h24
  · rcases Nat.lt_or_ge b 50373130 with h12 | h12
    · rcases Nat.lt_or_ge b 50373070 with h6 | h6
      · rcases Nat.lt_or_ge b 50373040 with h3 | h3
        · rcases Nat.lt_or_ge b 50373020 with h1 | h1
          · rcases Nat.lt_or_ge b 50373010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1651 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1652 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50373030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1653 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1654 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373060 with h5 | h5
          · rcases Nat.lt_or_ge b 50373050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1655 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1656 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1657 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50373100 with h9 | h9
        · rcases Nat.lt_or_ge b 50373090 with h8 | h8
          · rcases Nat.lt_or_ge b 50373080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1658 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1659 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1660 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373120 with h11 | h11
          · rcases Nat.lt_or_ge b 50373110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1661 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1662 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1663 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50373190 with h18 | h18
      · rcases Nat.lt_or_ge b 50373160 with h15 | h15
        · rcases Nat.lt_or_ge b 50373150 with h14 | h14
          · rcases Nat.lt_or_ge b 50373140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1664 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1665 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1666 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373180 with h17 | h17
          · rcases Nat.lt_or_ge b 50373170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1667 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1668 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1669 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50373220 with h21 | h21
        · rcases Nat.lt_or_ge b 50373210 with h20 | h20
          · rcases Nat.lt_or_ge b 50373200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1670 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1671 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1672 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373240 with h23 | h23
          · rcases Nat.lt_or_ge b 50373230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1673 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1674 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1675 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50373380 with h37 | h37
    · rcases Nat.lt_or_ge b 50373320 with h31 | h31
      · rcases Nat.lt_or_ge b 50373290 with h28 | h28
        · rcases Nat.lt_or_ge b 50373270 with h26 | h26
          · rcases Nat.lt_or_ge b 50373260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1676 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1677 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50373280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1678 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1679 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373310 with h30 | h30
          · rcases Nat.lt_or_ge b 50373300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1680 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1681 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1682 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50373350 with h34 | h34
        · rcases Nat.lt_or_ge b 50373340 with h33 | h33
          · rcases Nat.lt_or_ge b 50373330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1683 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1684 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1685 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373370 with h36 | h36
          · rcases Nat.lt_or_ge b 50373360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1686 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1687 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1688 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50373440 with h43 | h43
      · rcases Nat.lt_or_ge b 50373410 with h40 | h40
        · rcases Nat.lt_or_ge b 50373400 with h39 | h39
          · rcases Nat.lt_or_ge b 50373390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1689 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1690 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1691 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373430 with h42 | h42
          · rcases Nat.lt_or_ge b 50373420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1692 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1693 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1694 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50373470 with h46 | h46
        · rcases Nat.lt_or_ge b 50373460 with h45 | h45
          · rcases Nat.lt_or_ge b 50373450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1695 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1696 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1697 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50373490 with h48 | h48
          · rcases Nat.lt_or_ge b 50373480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1698 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1699 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k1700 b hb (by omega) (by omega)
