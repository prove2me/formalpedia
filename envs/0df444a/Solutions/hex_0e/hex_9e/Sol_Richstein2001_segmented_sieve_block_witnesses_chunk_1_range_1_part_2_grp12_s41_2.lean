-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:23:24.918774+00:00
-- url     : https://prove2.me/submissions/1b0d4eb6-444d-412c-a155-11e9e6d7db34

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_71.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2001
import Theorems.hex_76.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2002
import Theorems.hex_81.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2003
import Theorems.hex_3d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2004
import Theorems.hex_f4.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2005
import Theorems.hex_dd.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2006
import Theorems.hex_76.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2007
import Theorems.hex_ea.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2008
import Theorems.hex_cd.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2009
import Theorems.hex_16.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2010
import Theorems.hex_83.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2011
import Theorems.hex_44.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2012
import Theorems.hex_9f.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2013
import Theorems.hex_87.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2014
import Theorems.hex_ce.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2015
import Theorems.hex_58.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2016
import Theorems.hex_0e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2017
import Theorems.hex_bf.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2018
import Theorems.hex_1a.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2019
import Theorems.hex_0e.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2020
import Theorems.hex_79.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2021
import Theorems.hex_2a.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2022
import Theorems.hex_c6.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2023
import Theorems.hex_b1.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2024
import Theorems.hex_72.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2025
import Theorems.hex_e3.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2026
import Theorems.hex_ea.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2027
import Theorems.hex_e4.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2028
import Theorems.hex_80.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2029
import Theorems.hex_2f.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2030
import Theorems.hex_85.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2031
import Theorems.hex_a1.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2032
import Theorems.hex_e8.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2033
import Theorems.hex_c1.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2034
import Theorems.hex_c2.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2035
import Theorems.hex_43.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2036
import Theorems.hex_8c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2037
import Theorems.hex_02.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2038
import Theorems.hex_7a.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2039
import Theorems.hex_f9.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2040
import Theorems.hex_e2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2041
import Theorems.hex_e3.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2042
import Theorems.hex_96.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2043
import Theorems.hex_bc.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2044
import Theorems.hex_15.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2045
import Theorems.hex_df.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2046
import Theorems.hex_63.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2047
import Theorems.hex_cb.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2048
import Theorems.hex_11.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2049
import Theorems.hex_a0.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51460000 <= b) (hhi : b < 51460500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51460250 : b < 51460250 then
    if h_51460120 : b < 51460120 then
      if h_51460060 : b < 51460060 then
        if h_51460030 : b < 51460030 then
          if h_51460010 : b < 51460010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2001 b hb (by omega) (by omega)
          else
            if h_51460020 : b < 51460020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2003 b hb (by omega) (by omega)
        else
          if h_51460040 : b < 51460040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2004 b hb (by omega) (by omega)
          else
            if h_51460050 : b < 51460050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2006 b hb (by omega) (by omega)
      else
        if h_51460090 : b < 51460090 then
          if h_51460070 : b < 51460070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2007 b hb (by omega) (by omega)
          else
            if h_51460080 : b < 51460080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2009 b hb (by omega) (by omega)
        else
          if h_51460100 : b < 51460100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2010 b hb (by omega) (by omega)
          else
            if h_51460110 : b < 51460110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2012 b hb (by omega) (by omega)
    else
      if h_51460180 : b < 51460180 then
        if h_51460150 : b < 51460150 then
          if h_51460130 : b < 51460130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2013 b hb (by omega) (by omega)
          else
            if h_51460140 : b < 51460140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2015 b hb (by omega) (by omega)
        else
          if h_51460160 : b < 51460160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2016 b hb (by omega) (by omega)
          else
            if h_51460170 : b < 51460170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2018 b hb (by omega) (by omega)
      else
        if h_51460210 : b < 51460210 then
          if h_51460190 : b < 51460190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2019 b hb (by omega) (by omega)
          else
            if h_51460200 : b < 51460200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2021 b hb (by omega) (by omega)
        else
          if h_51460230 : b < 51460230 then
            if h_51460220 : b < 51460220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2023 b hb (by omega) (by omega)
          else
            if h_51460240 : b < 51460240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2025 b hb (by omega) (by omega)
  else
    if h_51460370 : b < 51460370 then
      if h_51460310 : b < 51460310 then
        if h_51460280 : b < 51460280 then
          if h_51460260 : b < 51460260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2026 b hb (by omega) (by omega)
          else
            if h_51460270 : b < 51460270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2028 b hb (by omega) (by omega)
        else
          if h_51460290 : b < 51460290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2029 b hb (by omega) (by omega)
          else
            if h_51460300 : b < 51460300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2031 b hb (by omega) (by omega)
      else
        if h_51460340 : b < 51460340 then
          if h_51460320 : b < 51460320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2032 b hb (by omega) (by omega)
          else
            if h_51460330 : b < 51460330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2034 b hb (by omega) (by omega)
        else
          if h_51460350 : b < 51460350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2035 b hb (by omega) (by omega)
          else
            if h_51460360 : b < 51460360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2037 b hb (by omega) (by omega)
    else
      if h_51460430 : b < 51460430 then
        if h_51460400 : b < 51460400 then
          if h_51460380 : b < 51460380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2038 b hb (by omega) (by omega)
          else
            if h_51460390 : b < 51460390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2040 b hb (by omega) (by omega)
        else
          if h_51460410 : b < 51460410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2041 b hb (by omega) (by omega)
          else
            if h_51460420 : b < 51460420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2043 b hb (by omega) (by omega)
      else
        if h_51460460 : b < 51460460 then
          if h_51460440 : b < 51460440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2044 b hb (by omega) (by omega)
          else
            if h_51460450 : b < 51460450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2046 b hb (by omega) (by omega)
        else
          if h_51460480 : b < 51460480 then
            if h_51460470 : b < 51460470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2048 b hb (by omega) (by omega)
          else
            if h_51460490 : b < 51460490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2050 b hb (by omega) (by omega)
