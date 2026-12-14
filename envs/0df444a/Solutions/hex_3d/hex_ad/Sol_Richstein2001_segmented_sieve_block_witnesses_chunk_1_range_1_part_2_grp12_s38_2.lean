-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:23:25.039866+00:00
-- url     : https://prove2.me/submissions/86c7ced2-e16d-4635-80df-bc848ad0649f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ab.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1851
import Theorems.hex_c1.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1852
import Theorems.hex_29.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1853
import Theorems.hex_11.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1854
import Theorems.hex_e3.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1855
import Theorems.hex_2d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1856
import Theorems.hex_fa.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1857
import Theorems.hex_fe.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1858
import Theorems.hex_54.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1859
import Theorems.hex_b1.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1860
import Theorems.hex_ce.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1861
import Theorems.hex_e2.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1862
import Theorems.hex_35.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1863
import Theorems.hex_ad.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1864
import Theorems.hex_66.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1865
import Theorems.hex_e2.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1866
import Theorems.hex_9a.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1867
import Theorems.hex_3f.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1868
import Theorems.hex_f5.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1869
import Theorems.hex_48.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1870
import Theorems.hex_80.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1871
import Theorems.hex_c8.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1872
import Theorems.hex_56.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1873
import Theorems.hex_57.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1874
import Theorems.hex_a4.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1875
import Theorems.hex_e1.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1876
import Theorems.hex_dd.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1877
import Theorems.hex_4d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1878
import Theorems.hex_58.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1879
import Theorems.hex_58.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1880
import Theorems.hex_47.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1881
import Theorems.hex_76.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1882
import Theorems.hex_b9.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1883
import Theorems.hex_ac.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1884
import Theorems.hex_46.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1885
import Theorems.hex_9a.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1886
import Theorems.hex_03.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1887
import Theorems.hex_e3.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1888
import Theorems.hex_c8.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1889
import Theorems.hex_c9.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1890
import Theorems.hex_57.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1891
import Theorems.hex_64.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1892
import Theorems.hex_65.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1893
import Theorems.hex_4e.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1894
import Theorems.hex_dd.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1895
import Theorems.hex_ba.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1896
import Theorems.hex_f6.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1897
import Theorems.hex_f4.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1898
import Theorems.hex_97.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1899
import Theorems.hex_3f.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51458500 <= b) (hhi : b < 51459000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51458750 : b < 51458750 then
    if h_51458620 : b < 51458620 then
      if h_51458560 : b < 51458560 then
        if h_51458530 : b < 51458530 then
          if h_51458510 : b < 51458510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1851 b hb (by omega) (by omega)
          else
            if h_51458520 : b < 51458520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1853 b hb (by omega) (by omega)
        else
          if h_51458540 : b < 51458540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1854 b hb (by omega) (by omega)
          else
            if h_51458550 : b < 51458550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1856 b hb (by omega) (by omega)
      else
        if h_51458590 : b < 51458590 then
          if h_51458570 : b < 51458570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1857 b hb (by omega) (by omega)
          else
            if h_51458580 : b < 51458580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1859 b hb (by omega) (by omega)
        else
          if h_51458600 : b < 51458600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1860 b hb (by omega) (by omega)
          else
            if h_51458610 : b < 51458610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1862 b hb (by omega) (by omega)
    else
      if h_51458680 : b < 51458680 then
        if h_51458650 : b < 51458650 then
          if h_51458630 : b < 51458630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1863 b hb (by omega) (by omega)
          else
            if h_51458640 : b < 51458640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1865 b hb (by omega) (by omega)
        else
          if h_51458660 : b < 51458660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1866 b hb (by omega) (by omega)
          else
            if h_51458670 : b < 51458670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1868 b hb (by omega) (by omega)
      else
        if h_51458710 : b < 51458710 then
          if h_51458690 : b < 51458690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1869 b hb (by omega) (by omega)
          else
            if h_51458700 : b < 51458700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1871 b hb (by omega) (by omega)
        else
          if h_51458730 : b < 51458730 then
            if h_51458720 : b < 51458720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1873 b hb (by omega) (by omega)
          else
            if h_51458740 : b < 51458740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1875 b hb (by omega) (by omega)
  else
    if h_51458870 : b < 51458870 then
      if h_51458810 : b < 51458810 then
        if h_51458780 : b < 51458780 then
          if h_51458760 : b < 51458760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1876 b hb (by omega) (by omega)
          else
            if h_51458770 : b < 51458770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1878 b hb (by omega) (by omega)
        else
          if h_51458790 : b < 51458790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1879 b hb (by omega) (by omega)
          else
            if h_51458800 : b < 51458800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1881 b hb (by omega) (by omega)
      else
        if h_51458840 : b < 51458840 then
          if h_51458820 : b < 51458820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1882 b hb (by omega) (by omega)
          else
            if h_51458830 : b < 51458830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1884 b hb (by omega) (by omega)
        else
          if h_51458850 : b < 51458850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1885 b hb (by omega) (by omega)
          else
            if h_51458860 : b < 51458860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1887 b hb (by omega) (by omega)
    else
      if h_51458930 : b < 51458930 then
        if h_51458900 : b < 51458900 then
          if h_51458880 : b < 51458880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1888 b hb (by omega) (by omega)
          else
            if h_51458890 : b < 51458890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1890 b hb (by omega) (by omega)
        else
          if h_51458910 : b < 51458910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1891 b hb (by omega) (by omega)
          else
            if h_51458920 : b < 51458920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1893 b hb (by omega) (by omega)
      else
        if h_51458960 : b < 51458960 then
          if h_51458940 : b < 51458940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1894 b hb (by omega) (by omega)
          else
            if h_51458950 : b < 51458950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1896 b hb (by omega) (by omega)
        else
          if h_51458980 : b < 51458980 then
            if h_51458970 : b < 51458970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1898 b hb (by omega) (by omega)
          else
            if h_51458990 : b < 51458990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1900 b hb (by omega) (by omega)
