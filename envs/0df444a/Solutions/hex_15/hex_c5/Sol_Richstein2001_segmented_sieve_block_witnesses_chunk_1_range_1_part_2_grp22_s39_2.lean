-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:44.229224+00:00
-- url     : https://prove2.me/submissions/b09ff613-9d4e-4ce1-b423-bb6bf21319cd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_01.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1901
import Theorems.hex_ac.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1902
import Theorems.hex_ef.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1903
import Theorems.hex_0b.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1904
import Theorems.hex_0d.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1905
import Theorems.hex_0c.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1906
import Theorems.hex_9f.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1907
import Theorems.hex_4c.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1908
import Theorems.hex_f7.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1909
import Theorems.hex_3b.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1910
import Theorems.hex_84.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1911
import Theorems.hex_34.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1912
import Theorems.hex_0e.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1913
import Theorems.hex_c0.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1914
import Theorems.hex_75.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1915
import Theorems.hex_a5.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1916
import Theorems.hex_61.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1917
import Theorems.hex_73.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1918
import Theorems.hex_37.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1919
import Theorems.hex_ca.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1920
import Theorems.hex_38.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1921
import Theorems.hex_64.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1922
import Theorems.hex_02.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1923
import Theorems.hex_ee.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1924
import Theorems.hex_51.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1925
import Theorems.hex_96.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1926
import Theorems.hex_0c.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1927
import Theorems.hex_3e.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1928
import Theorems.hex_d7.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1929
import Theorems.hex_48.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1930
import Theorems.hex_b9.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1931
import Theorems.hex_24.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1932
import Theorems.hex_c0.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1933
import Theorems.hex_3e.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1934
import Theorems.hex_23.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1935
import Theorems.hex_e7.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1936
import Theorems.hex_28.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1937
import Theorems.hex_67.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1938
import Theorems.hex_83.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1939
import Theorems.hex_2f.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1940
import Theorems.hex_ce.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1941
import Theorems.hex_56.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1942
import Theorems.hex_07.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1943
import Theorems.hex_b4.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1944
import Theorems.hex_95.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1945
import Theorems.hex_b6.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1946
import Theorems.hex_5f.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1947
import Theorems.hex_92.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1948
import Theorems.hex_51.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1949
import Theorems.hex_4a.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51859000 <= b) (hhi : b < 51859500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51859250 : b < 51859250 then
    if h_51859120 : b < 51859120 then
      if h_51859060 : b < 51859060 then
        if h_51859030 : b < 51859030 then
          if h_51859010 : b < 51859010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1901 b hb (by omega) (by omega)
          else
            if h_51859020 : b < 51859020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1903 b hb (by omega) (by omega)
        else
          if h_51859040 : b < 51859040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1904 b hb (by omega) (by omega)
          else
            if h_51859050 : b < 51859050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1906 b hb (by omega) (by omega)
      else
        if h_51859090 : b < 51859090 then
          if h_51859070 : b < 51859070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1907 b hb (by omega) (by omega)
          else
            if h_51859080 : b < 51859080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1909 b hb (by omega) (by omega)
        else
          if h_51859100 : b < 51859100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1910 b hb (by omega) (by omega)
          else
            if h_51859110 : b < 51859110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1912 b hb (by omega) (by omega)
    else
      if h_51859180 : b < 51859180 then
        if h_51859150 : b < 51859150 then
          if h_51859130 : b < 51859130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1913 b hb (by omega) (by omega)
          else
            if h_51859140 : b < 51859140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1915 b hb (by omega) (by omega)
        else
          if h_51859160 : b < 51859160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1916 b hb (by omega) (by omega)
          else
            if h_51859170 : b < 51859170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1918 b hb (by omega) (by omega)
      else
        if h_51859210 : b < 51859210 then
          if h_51859190 : b < 51859190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1919 b hb (by omega) (by omega)
          else
            if h_51859200 : b < 51859200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1921 b hb (by omega) (by omega)
        else
          if h_51859230 : b < 51859230 then
            if h_51859220 : b < 51859220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1923 b hb (by omega) (by omega)
          else
            if h_51859240 : b < 51859240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1925 b hb (by omega) (by omega)
  else
    if h_51859370 : b < 51859370 then
      if h_51859310 : b < 51859310 then
        if h_51859280 : b < 51859280 then
          if h_51859260 : b < 51859260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1926 b hb (by omega) (by omega)
          else
            if h_51859270 : b < 51859270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1928 b hb (by omega) (by omega)
        else
          if h_51859290 : b < 51859290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1929 b hb (by omega) (by omega)
          else
            if h_51859300 : b < 51859300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1931 b hb (by omega) (by omega)
      else
        if h_51859340 : b < 51859340 then
          if h_51859320 : b < 51859320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1932 b hb (by omega) (by omega)
          else
            if h_51859330 : b < 51859330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1934 b hb (by omega) (by omega)
        else
          if h_51859350 : b < 51859350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1935 b hb (by omega) (by omega)
          else
            if h_51859360 : b < 51859360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1937 b hb (by omega) (by omega)
    else
      if h_51859430 : b < 51859430 then
        if h_51859400 : b < 51859400 then
          if h_51859380 : b < 51859380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1938 b hb (by omega) (by omega)
          else
            if h_51859390 : b < 51859390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1940 b hb (by omega) (by omega)
        else
          if h_51859410 : b < 51859410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1941 b hb (by omega) (by omega)
          else
            if h_51859420 : b < 51859420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1943 b hb (by omega) (by omega)
      else
        if h_51859460 : b < 51859460 then
          if h_51859440 : b < 51859440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1944 b hb (by omega) (by omega)
          else
            if h_51859450 : b < 51859450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1946 b hb (by omega) (by omega)
        else
          if h_51859480 : b < 51859480 then
            if h_51859470 : b < 51859470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1948 b hb (by omega) (by omega)
          else
            if h_51859490 : b < 51859490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1950 b hb (by omega) (by omega)
