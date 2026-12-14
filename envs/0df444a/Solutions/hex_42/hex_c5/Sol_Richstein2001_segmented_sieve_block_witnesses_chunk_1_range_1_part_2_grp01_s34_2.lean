-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:51:07.370084+00:00
-- url     : https://prove2.me/submissions/8eda2dd1-bf38-4396-86eb-b40881d8fd1d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_01.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1651
import Theorems.hex_9c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1652
import Theorems.hex_94.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1653
import Theorems.hex_2a.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1654
import Theorems.hex_9d.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1655
import Theorems.hex_ef.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1656
import Theorems.hex_41.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1657
import Theorems.hex_22.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1658
import Theorems.hex_de.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1659
import Theorems.hex_00.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1660
import Theorems.hex_05.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1661
import Theorems.hex_d7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1662
import Theorems.hex_a4.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1663
import Theorems.hex_9c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1664
import Theorems.hex_de.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1665
import Theorems.hex_7b.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1666
import Theorems.hex_89.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1667
import Theorems.hex_2e.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1668
import Theorems.hex_ce.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1669
import Theorems.hex_f2.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1670
import Theorems.hex_be.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1671
import Theorems.hex_76.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1672
import Theorems.hex_df.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1673
import Theorems.hex_35.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1674
import Theorems.hex_e2.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1675
import Theorems.hex_e3.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1676
import Theorems.hex_6f.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1677
import Theorems.hex_1c.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1678
import Theorems.hex_d5.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1679
import Theorems.hex_46.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1680
import Theorems.hex_9a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1681
import Theorems.hex_9d.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1682
import Theorems.hex_c2.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1683
import Theorems.hex_a8.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1684
import Theorems.hex_42.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1685
import Theorems.hex_56.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1686
import Theorems.hex_39.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1687
import Theorems.hex_e9.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1688
import Theorems.hex_38.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1689
import Theorems.hex_dd.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1690
import Theorems.hex_a4.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1691
import Theorems.hex_7c.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1692
import Theorems.hex_4c.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1693
import Theorems.hex_77.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1694
import Theorems.hex_6d.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1695
import Theorems.hex_ba.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1696
import Theorems.hex_2e.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1697
import Theorems.hex_ad.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1698
import Theorems.hex_67.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1699
import Theorems.hex_c7.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1700

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51016500 <= b) (hhi : b < 51017000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51016750 : b < 51016750 then
    if h_51016620 : b < 51016620 then
      if h_51016560 : b < 51016560 then
        if h_51016530 : b < 51016530 then
          if h_51016510 : b < 51016510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1651 b hb (by omega) (by omega)
          else
            if h_51016520 : b < 51016520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1652 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1653 b hb (by omega) (by omega)
        else
          if h_51016540 : b < 51016540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1654 b hb (by omega) (by omega)
          else
            if h_51016550 : b < 51016550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1655 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1656 b hb (by omega) (by omega)
      else
        if h_51016590 : b < 51016590 then
          if h_51016570 : b < 51016570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1657 b hb (by omega) (by omega)
          else
            if h_51016580 : b < 51016580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1658 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1659 b hb (by omega) (by omega)
        else
          if h_51016600 : b < 51016600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1660 b hb (by omega) (by omega)
          else
            if h_51016610 : b < 51016610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1661 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1662 b hb (by omega) (by omega)
    else
      if h_51016680 : b < 51016680 then
        if h_51016650 : b < 51016650 then
          if h_51016630 : b < 51016630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1663 b hb (by omega) (by omega)
          else
            if h_51016640 : b < 51016640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1664 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1665 b hb (by omega) (by omega)
        else
          if h_51016660 : b < 51016660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1666 b hb (by omega) (by omega)
          else
            if h_51016670 : b < 51016670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1667 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1668 b hb (by omega) (by omega)
      else
        if h_51016710 : b < 51016710 then
          if h_51016690 : b < 51016690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1669 b hb (by omega) (by omega)
          else
            if h_51016700 : b < 51016700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1670 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1671 b hb (by omega) (by omega)
        else
          if h_51016730 : b < 51016730 then
            if h_51016720 : b < 51016720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1672 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1673 b hb (by omega) (by omega)
          else
            if h_51016740 : b < 51016740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1674 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1675 b hb (by omega) (by omega)
  else
    if h_51016870 : b < 51016870 then
      if h_51016810 : b < 51016810 then
        if h_51016780 : b < 51016780 then
          if h_51016760 : b < 51016760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1676 b hb (by omega) (by omega)
          else
            if h_51016770 : b < 51016770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1677 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1678 b hb (by omega) (by omega)
        else
          if h_51016790 : b < 51016790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1679 b hb (by omega) (by omega)
          else
            if h_51016800 : b < 51016800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1680 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1681 b hb (by omega) (by omega)
      else
        if h_51016840 : b < 51016840 then
          if h_51016820 : b < 51016820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1682 b hb (by omega) (by omega)
          else
            if h_51016830 : b < 51016830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1683 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1684 b hb (by omega) (by omega)
        else
          if h_51016850 : b < 51016850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1685 b hb (by omega) (by omega)
          else
            if h_51016860 : b < 51016860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1686 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1687 b hb (by omega) (by omega)
    else
      if h_51016930 : b < 51016930 then
        if h_51016900 : b < 51016900 then
          if h_51016880 : b < 51016880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1688 b hb (by omega) (by omega)
          else
            if h_51016890 : b < 51016890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1689 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1690 b hb (by omega) (by omega)
        else
          if h_51016910 : b < 51016910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1691 b hb (by omega) (by omega)
          else
            if h_51016920 : b < 51016920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1692 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1693 b hb (by omega) (by omega)
      else
        if h_51016960 : b < 51016960 then
          if h_51016940 : b < 51016940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1694 b hb (by omega) (by omega)
          else
            if h_51016950 : b < 51016950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1695 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1696 b hb (by omega) (by omega)
        else
          if h_51016980 : b < 51016980 then
            if h_51016970 : b < 51016970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1697 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1698 b hb (by omega) (by omega)
          else
            if h_51016990 : b < 51016990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1699 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k1700 b hb (by omega) (by omega)
