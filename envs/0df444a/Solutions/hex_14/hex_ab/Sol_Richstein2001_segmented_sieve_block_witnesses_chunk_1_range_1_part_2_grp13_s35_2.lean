-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:26:43.975543+00:00
-- url     : https://prove2.me/submissions/657519b1-524f-4f37-9e1e-2a4a3a6aa54d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e3.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1701
import Theorems.hex_6d.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1702
import Theorems.hex_a2.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1703
import Theorems.hex_ef.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1704
import Theorems.hex_c0.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1705
import Theorems.hex_8a.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1706
import Theorems.hex_05.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1707
import Theorems.hex_d5.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1708
import Theorems.hex_c5.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1709
import Theorems.hex_f3.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1710
import Theorems.hex_38.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1711
import Theorems.hex_a5.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1712
import Theorems.hex_46.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1713
import Theorems.hex_69.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1714
import Theorems.hex_04.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1715
import Theorems.hex_af.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1716
import Theorems.hex_f5.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1717
import Theorems.hex_9b.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1718
import Theorems.hex_3d.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1719
import Theorems.hex_91.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1720
import Theorems.hex_bc.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1721
import Theorems.hex_c0.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1722
import Theorems.hex_be.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1723
import Theorems.hex_bb.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1724
import Theorems.hex_38.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1725
import Theorems.hex_bf.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1726
import Theorems.hex_be.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1727
import Theorems.hex_4e.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1728
import Theorems.hex_de.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1729
import Theorems.hex_a4.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1730
import Theorems.hex_bf.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1731
import Theorems.hex_6c.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1732
import Theorems.hex_94.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1733
import Theorems.hex_af.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1734
import Theorems.hex_03.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1735
import Theorems.hex_4c.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1736
import Theorems.hex_1d.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1737
import Theorems.hex_0c.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1738
import Theorems.hex_53.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1739
import Theorems.hex_6f.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1740
import Theorems.hex_00.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1741
import Theorems.hex_73.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1742
import Theorems.hex_97.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1743
import Theorems.hex_0c.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1744
import Theorems.hex_27.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1745
import Theorems.hex_c7.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1746
import Theorems.hex_fe.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1747
import Theorems.hex_1f.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1748
import Theorems.hex_00.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1749
import Theorems.hex_34.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51497000 <= b) (hhi : b < 51497500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51497250 : b < 51497250 then
    if h_51497120 : b < 51497120 then
      if h_51497060 : b < 51497060 then
        if h_51497030 : b < 51497030 then
          if h_51497010 : b < 51497010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1701 b hb (by omega) (by omega)
          else
            if h_51497020 : b < 51497020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1703 b hb (by omega) (by omega)
        else
          if h_51497040 : b < 51497040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1704 b hb (by omega) (by omega)
          else
            if h_51497050 : b < 51497050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1706 b hb (by omega) (by omega)
      else
        if h_51497090 : b < 51497090 then
          if h_51497070 : b < 51497070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1707 b hb (by omega) (by omega)
          else
            if h_51497080 : b < 51497080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1709 b hb (by omega) (by omega)
        else
          if h_51497100 : b < 51497100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1710 b hb (by omega) (by omega)
          else
            if h_51497110 : b < 51497110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1712 b hb (by omega) (by omega)
    else
      if h_51497180 : b < 51497180 then
        if h_51497150 : b < 51497150 then
          if h_51497130 : b < 51497130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1713 b hb (by omega) (by omega)
          else
            if h_51497140 : b < 51497140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1715 b hb (by omega) (by omega)
        else
          if h_51497160 : b < 51497160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1716 b hb (by omega) (by omega)
          else
            if h_51497170 : b < 51497170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1718 b hb (by omega) (by omega)
      else
        if h_51497210 : b < 51497210 then
          if h_51497190 : b < 51497190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1719 b hb (by omega) (by omega)
          else
            if h_51497200 : b < 51497200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1721 b hb (by omega) (by omega)
        else
          if h_51497230 : b < 51497230 then
            if h_51497220 : b < 51497220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1723 b hb (by omega) (by omega)
          else
            if h_51497240 : b < 51497240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1725 b hb (by omega) (by omega)
  else
    if h_51497370 : b < 51497370 then
      if h_51497310 : b < 51497310 then
        if h_51497280 : b < 51497280 then
          if h_51497260 : b < 51497260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1726 b hb (by omega) (by omega)
          else
            if h_51497270 : b < 51497270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1728 b hb (by omega) (by omega)
        else
          if h_51497290 : b < 51497290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1729 b hb (by omega) (by omega)
          else
            if h_51497300 : b < 51497300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1731 b hb (by omega) (by omega)
      else
        if h_51497340 : b < 51497340 then
          if h_51497320 : b < 51497320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1732 b hb (by omega) (by omega)
          else
            if h_51497330 : b < 51497330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1734 b hb (by omega) (by omega)
        else
          if h_51497350 : b < 51497350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1735 b hb (by omega) (by omega)
          else
            if h_51497360 : b < 51497360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1737 b hb (by omega) (by omega)
    else
      if h_51497430 : b < 51497430 then
        if h_51497400 : b < 51497400 then
          if h_51497380 : b < 51497380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1738 b hb (by omega) (by omega)
          else
            if h_51497390 : b < 51497390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1740 b hb (by omega) (by omega)
        else
          if h_51497410 : b < 51497410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1741 b hb (by omega) (by omega)
          else
            if h_51497420 : b < 51497420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1743 b hb (by omega) (by omega)
      else
        if h_51497460 : b < 51497460 then
          if h_51497440 : b < 51497440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1744 b hb (by omega) (by omega)
          else
            if h_51497450 : b < 51497450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1746 b hb (by omega) (by omega)
        else
          if h_51497480 : b < 51497480 then
            if h_51497470 : b < 51497470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1748 b hb (by omega) (by omega)
          else
            if h_51497490 : b < 51497490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1750 b hb (by omega) (by omega)
