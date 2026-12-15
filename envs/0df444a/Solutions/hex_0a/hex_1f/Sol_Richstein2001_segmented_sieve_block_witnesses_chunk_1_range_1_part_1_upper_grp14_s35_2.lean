-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:26:22.873141+00:00
-- url     : https://prove2.me/submissions/b87ebe2a-37ec-48fa-8a0b-2f9bc8ed06ae

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_32.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1701
import Theorems.hex_59.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1702
import Theorems.hex_45.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1703
import Theorems.hex_e5.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1704
import Theorems.hex_36.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1705
import Theorems.hex_a4.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1706
import Theorems.hex_0d.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1707
import Theorems.hex_fa.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1708
import Theorems.hex_7b.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1709
import Theorems.hex_b4.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1710
import Theorems.hex_24.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1711
import Theorems.hex_8f.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1712
import Theorems.hex_2d.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1713
import Theorems.hex_ec.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1714
import Theorems.hex_93.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1715
import Theorems.hex_f7.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1716
import Theorems.hex_34.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1717
import Theorems.hex_3c.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1718
import Theorems.hex_fc.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1719
import Theorems.hex_a2.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1720
import Theorems.hex_2a.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1721
import Theorems.hex_15.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1722
import Theorems.hex_43.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1723
import Theorems.hex_9b.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1724
import Theorems.hex_b2.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1725
import Theorems.hex_21.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1726
import Theorems.hex_04.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1727
import Theorems.hex_9c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1728
import Theorems.hex_0d.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1729
import Theorems.hex_5f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1730
import Theorems.hex_2a.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1731
import Theorems.hex_7c.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1732
import Theorems.hex_ff.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1733
import Theorems.hex_2c.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1734
import Theorems.hex_5b.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1735
import Theorems.hex_c7.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1736
import Theorems.hex_57.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1737
import Theorems.hex_03.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1738
import Theorems.hex_ab.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1739
import Theorems.hex_96.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1740
import Theorems.hex_8b.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1741
import Theorems.hex_e6.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1742
import Theorems.hex_25.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1743
import Theorems.hex_5f.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1744
import Theorems.hex_20.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1745
import Theorems.hex_88.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1746
import Theorems.hex_5f.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1747
import Theorems.hex_09.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1748
import Theorems.hex_d4.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1749
import Theorems.hex_a4.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50670500 <= b) (hhi : b < 50671000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50670750 : b < 50670750 then
    if h_50670620 : b < 50670620 then
      if h_50670560 : b < 50670560 then
        if h_50670530 : b < 50670530 then
          if h_50670510 : b < 50670510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1701 b hb (by omega) (by omega)
          else
            if h_50670520 : b < 50670520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1703 b hb (by omega) (by omega)
        else
          if h_50670540 : b < 50670540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1704 b hb (by omega) (by omega)
          else
            if h_50670550 : b < 50670550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1706 b hb (by omega) (by omega)
      else
        if h_50670590 : b < 50670590 then
          if h_50670570 : b < 50670570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1707 b hb (by omega) (by omega)
          else
            if h_50670580 : b < 50670580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1709 b hb (by omega) (by omega)
        else
          if h_50670600 : b < 50670600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1710 b hb (by omega) (by omega)
          else
            if h_50670610 : b < 50670610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1712 b hb (by omega) (by omega)
    else
      if h_50670680 : b < 50670680 then
        if h_50670650 : b < 50670650 then
          if h_50670630 : b < 50670630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1713 b hb (by omega) (by omega)
          else
            if h_50670640 : b < 50670640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1715 b hb (by omega) (by omega)
        else
          if h_50670660 : b < 50670660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1716 b hb (by omega) (by omega)
          else
            if h_50670670 : b < 50670670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1718 b hb (by omega) (by omega)
      else
        if h_50670710 : b < 50670710 then
          if h_50670690 : b < 50670690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1719 b hb (by omega) (by omega)
          else
            if h_50670700 : b < 50670700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1721 b hb (by omega) (by omega)
        else
          if h_50670730 : b < 50670730 then
            if h_50670720 : b < 50670720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1723 b hb (by omega) (by omega)
          else
            if h_50670740 : b < 50670740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1725 b hb (by omega) (by omega)
  else
    if h_50670870 : b < 50670870 then
      if h_50670810 : b < 50670810 then
        if h_50670780 : b < 50670780 then
          if h_50670760 : b < 50670760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1726 b hb (by omega) (by omega)
          else
            if h_50670770 : b < 50670770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1728 b hb (by omega) (by omega)
        else
          if h_50670790 : b < 50670790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1729 b hb (by omega) (by omega)
          else
            if h_50670800 : b < 50670800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1731 b hb (by omega) (by omega)
      else
        if h_50670840 : b < 50670840 then
          if h_50670820 : b < 50670820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1732 b hb (by omega) (by omega)
          else
            if h_50670830 : b < 50670830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1734 b hb (by omega) (by omega)
        else
          if h_50670850 : b < 50670850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1735 b hb (by omega) (by omega)
          else
            if h_50670860 : b < 50670860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1737 b hb (by omega) (by omega)
    else
      if h_50670930 : b < 50670930 then
        if h_50670900 : b < 50670900 then
          if h_50670880 : b < 50670880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1738 b hb (by omega) (by omega)
          else
            if h_50670890 : b < 50670890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1740 b hb (by omega) (by omega)
        else
          if h_50670910 : b < 50670910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1741 b hb (by omega) (by omega)
          else
            if h_50670920 : b < 50670920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1743 b hb (by omega) (by omega)
      else
        if h_50670960 : b < 50670960 then
          if h_50670940 : b < 50670940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1744 b hb (by omega) (by omega)
          else
            if h_50670950 : b < 50670950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1746 b hb (by omega) (by omega)
        else
          if h_50670980 : b < 50670980 then
            if h_50670970 : b < 50670970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1748 b hb (by omega) (by omega)
          else
            if h_50670990 : b < 50670990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k1750 b hb (by omega) (by omega)
