-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:00:38.748681+00:00
-- url     : https://prove2.me/submissions/19de8961-09cc-4155-ac0a-b51c8d444cd1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_be.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1001
import Theorems.hex_f4.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1002
import Theorems.hex_c1.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1003
import Theorems.hex_7c.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1004
import Theorems.hex_f0.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1005
import Theorems.hex_86.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1006
import Theorems.hex_2b.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1007
import Theorems.hex_fe.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1008
import Theorems.hex_a9.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1009
import Theorems.hex_d8.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1010
import Theorems.hex_4d.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1011
import Theorems.hex_59.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1012
import Theorems.hex_54.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1013
import Theorems.hex_25.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1014
import Theorems.hex_8f.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1015
import Theorems.hex_10.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1016
import Theorems.hex_d7.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1017
import Theorems.hex_6b.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1018
import Theorems.hex_34.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1019
import Theorems.hex_93.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1020
import Theorems.hex_f7.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1021
import Theorems.hex_22.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1022
import Theorems.hex_27.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1023
import Theorems.hex_3b.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1024
import Theorems.hex_d2.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1025
import Theorems.hex_23.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1026
import Theorems.hex_22.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1027
import Theorems.hex_8c.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1028
import Theorems.hex_5f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1029
import Theorems.hex_4c.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1030
import Theorems.hex_80.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1031
import Theorems.hex_11.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1032
import Theorems.hex_9a.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1033
import Theorems.hex_29.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1034
import Theorems.hex_f3.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1035
import Theorems.hex_86.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1036
import Theorems.hex_3a.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1037
import Theorems.hex_13.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1038
import Theorems.hex_52.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1039
import Theorems.hex_8d.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1040
import Theorems.hex_49.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1041
import Theorems.hex_aa.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1042
import Theorems.hex_47.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1043
import Theorems.hex_fe.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1044
import Theorems.hex_98.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1045
import Theorems.hex_f6.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1046
import Theorems.hex_89.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1047
import Theorems.hex_9c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1048
import Theorems.hex_c5.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1049
import Theorems.hex_eb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51770000 <= b) (hhi : b < 51770500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51770250 : b < 51770250 then
    if h_51770120 : b < 51770120 then
      if h_51770060 : b < 51770060 then
        if h_51770030 : b < 51770030 then
          if h_51770010 : b < 51770010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1001 b hb (by omega) (by omega)
          else
            if h_51770020 : b < 51770020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1003 b hb (by omega) (by omega)
        else
          if h_51770040 : b < 51770040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1004 b hb (by omega) (by omega)
          else
            if h_51770050 : b < 51770050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1006 b hb (by omega) (by omega)
      else
        if h_51770090 : b < 51770090 then
          if h_51770070 : b < 51770070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1007 b hb (by omega) (by omega)
          else
            if h_51770080 : b < 51770080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1009 b hb (by omega) (by omega)
        else
          if h_51770100 : b < 51770100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1010 b hb (by omega) (by omega)
          else
            if h_51770110 : b < 51770110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1012 b hb (by omega) (by omega)
    else
      if h_51770180 : b < 51770180 then
        if h_51770150 : b < 51770150 then
          if h_51770130 : b < 51770130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1013 b hb (by omega) (by omega)
          else
            if h_51770140 : b < 51770140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1015 b hb (by omega) (by omega)
        else
          if h_51770160 : b < 51770160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1016 b hb (by omega) (by omega)
          else
            if h_51770170 : b < 51770170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1018 b hb (by omega) (by omega)
      else
        if h_51770210 : b < 51770210 then
          if h_51770190 : b < 51770190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1019 b hb (by omega) (by omega)
          else
            if h_51770200 : b < 51770200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1021 b hb (by omega) (by omega)
        else
          if h_51770230 : b < 51770230 then
            if h_51770220 : b < 51770220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1023 b hb (by omega) (by omega)
          else
            if h_51770240 : b < 51770240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1025 b hb (by omega) (by omega)
  else
    if h_51770370 : b < 51770370 then
      if h_51770310 : b < 51770310 then
        if h_51770280 : b < 51770280 then
          if h_51770260 : b < 51770260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1026 b hb (by omega) (by omega)
          else
            if h_51770270 : b < 51770270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1028 b hb (by omega) (by omega)
        else
          if h_51770290 : b < 51770290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1029 b hb (by omega) (by omega)
          else
            if h_51770300 : b < 51770300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1031 b hb (by omega) (by omega)
      else
        if h_51770340 : b < 51770340 then
          if h_51770320 : b < 51770320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1032 b hb (by omega) (by omega)
          else
            if h_51770330 : b < 51770330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1034 b hb (by omega) (by omega)
        else
          if h_51770350 : b < 51770350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1035 b hb (by omega) (by omega)
          else
            if h_51770360 : b < 51770360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1037 b hb (by omega) (by omega)
    else
      if h_51770430 : b < 51770430 then
        if h_51770400 : b < 51770400 then
          if h_51770380 : b < 51770380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1038 b hb (by omega) (by omega)
          else
            if h_51770390 : b < 51770390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1040 b hb (by omega) (by omega)
        else
          if h_51770410 : b < 51770410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1041 b hb (by omega) (by omega)
          else
            if h_51770420 : b < 51770420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1043 b hb (by omega) (by omega)
      else
        if h_51770460 : b < 51770460 then
          if h_51770440 : b < 51770440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1044 b hb (by omega) (by omega)
          else
            if h_51770450 : b < 51770450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1046 b hb (by omega) (by omega)
        else
          if h_51770480 : b < 51770480 then
            if h_51770470 : b < 51770470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1048 b hb (by omega) (by omega)
          else
            if h_51770490 : b < 51770490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k1050 b hb (by omega) (by omega)
