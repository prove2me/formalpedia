-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s34
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T11:09:15.799977+00:00
-- url     : https://prove2.me/submissions/1285da9d-9a37-4801-bc33-c39173b17334

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ef.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1651
import Theorems.hex_50.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1652
import Theorems.hex_6c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1653
import Theorems.hex_0b.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1654
import Theorems.hex_f1.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1655
import Theorems.hex_a8.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1656
import Theorems.hex_03.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1657
import Theorems.hex_ff.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1658
import Theorems.hex_8c.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1659
import Theorems.hex_2a.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1660
import Theorems.hex_d0.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1661
import Theorems.hex_6b.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1662
import Theorems.hex_8c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1663
import Theorems.hex_60.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1664
import Theorems.hex_57.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1665
import Theorems.hex_a8.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1666
import Theorems.hex_8c.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1667
import Theorems.hex_25.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1668
import Theorems.hex_d2.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1669
import Theorems.hex_07.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1670
import Theorems.hex_46.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1671
import Theorems.hex_ea.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1672
import Theorems.hex_e5.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1673
import Theorems.hex_f8.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1674
import Theorems.hex_8a.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1675
import Theorems.hex_48.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1676
import Theorems.hex_28.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1677
import Theorems.hex_20.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1678
import Theorems.hex_63.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1679
import Theorems.hex_3a.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1680
import Theorems.hex_dc.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1681
import Theorems.hex_45.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1682
import Theorems.hex_bc.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1683
import Theorems.hex_96.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1684
import Theorems.hex_9b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1685
import Theorems.hex_e1.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1686
import Theorems.hex_ce.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1687
import Theorems.hex_d0.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1688
import Theorems.hex_9a.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1689
import Theorems.hex_1e.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1690
import Theorems.hex_49.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1691
import Theorems.hex_44.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1692
import Theorems.hex_64.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1693
import Theorems.hex_4c.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1694
import Theorems.hex_0c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1695
import Theorems.hex_1f.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1696
import Theorems.hex_9f.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1697
import Theorems.hex_f9.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1698
import Theorems.hex_2d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1699
import Theorems.hex_98.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s34` (blocks [51616500, 51617000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51616500 <= b) (hhi : b < 51617000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51616750 with h24 | h24
  · rcases Nat.lt_or_ge b 51616630 with h12 | h12
    · rcases Nat.lt_or_ge b 51616570 with h6 | h6
      · rcases Nat.lt_or_ge b 51616540 with h3 | h3
        · rcases Nat.lt_or_ge b 51616520 with h1 | h1
          · rcases Nat.lt_or_ge b 51616510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1651 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1652 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51616530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1653 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1654 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616560 with h5 | h5
          · rcases Nat.lt_or_ge b 51616550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1655 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1656 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1657 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51616600 with h9 | h9
        · rcases Nat.lt_or_ge b 51616590 with h8 | h8
          · rcases Nat.lt_or_ge b 51616580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1658 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1659 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1660 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616620 with h11 | h11
          · rcases Nat.lt_or_ge b 51616610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1661 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1662 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1663 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51616690 with h18 | h18
      · rcases Nat.lt_or_ge b 51616660 with h15 | h15
        · rcases Nat.lt_or_ge b 51616650 with h14 | h14
          · rcases Nat.lt_or_ge b 51616640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1664 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1665 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1666 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616680 with h17 | h17
          · rcases Nat.lt_or_ge b 51616670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1667 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1668 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1669 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51616720 with h21 | h21
        · rcases Nat.lt_or_ge b 51616710 with h20 | h20
          · rcases Nat.lt_or_ge b 51616700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1670 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1671 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1672 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616740 with h23 | h23
          · rcases Nat.lt_or_ge b 51616730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1673 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1674 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1675 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51616880 with h37 | h37
    · rcases Nat.lt_or_ge b 51616820 with h31 | h31
      · rcases Nat.lt_or_ge b 51616790 with h28 | h28
        · rcases Nat.lt_or_ge b 51616770 with h26 | h26
          · rcases Nat.lt_or_ge b 51616760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1676 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1677 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51616780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1678 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1679 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616810 with h30 | h30
          · rcases Nat.lt_or_ge b 51616800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1680 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1681 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1682 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51616850 with h34 | h34
        · rcases Nat.lt_or_ge b 51616840 with h33 | h33
          · rcases Nat.lt_or_ge b 51616830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1683 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1684 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1685 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616870 with h36 | h36
          · rcases Nat.lt_or_ge b 51616860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1686 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1687 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1688 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51616940 with h43 | h43
      · rcases Nat.lt_or_ge b 51616910 with h40 | h40
        · rcases Nat.lt_or_ge b 51616900 with h39 | h39
          · rcases Nat.lt_or_ge b 51616890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1689 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1690 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1691 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616930 with h42 | h42
          · rcases Nat.lt_or_ge b 51616920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1692 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1693 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1694 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51616970 with h46 | h46
        · rcases Nat.lt_or_ge b 51616960 with h45 | h45
          · rcases Nat.lt_or_ge b 51616950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1695 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1696 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1697 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51616990 with h48 | h48
          · rcases Nat.lt_or_ge b 51616980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1698 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1699 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1700 b hb (by omega) (by omega)
