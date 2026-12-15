-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s60
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:02:20.413757+00:00
-- url     : https://prove2.me/submissions/4e734591-ff63-4c6c-b869-f4990a9543e4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_32.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2951
import Theorems.hex_b8.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2952
import Theorems.hex_e0.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2953
import Theorems.hex_c3.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2954
import Theorems.hex_ed.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2955
import Theorems.hex_42.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2956
import Theorems.hex_c4.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2957
import Theorems.hex_d0.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2958
import Theorems.hex_91.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2959
import Theorems.hex_b0.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2960
import Theorems.hex_e9.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2961
import Theorems.hex_c1.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2962
import Theorems.hex_20.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2963
import Theorems.hex_cf.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2964
import Theorems.hex_22.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2965
import Theorems.hex_a0.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2966
import Theorems.hex_fd.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2967
import Theorems.hex_29.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2968
import Theorems.hex_dd.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2969
import Theorems.hex_a1.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2970
import Theorems.hex_5f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2971
import Theorems.hex_ec.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2972
import Theorems.hex_a6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2973
import Theorems.hex_8b.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2974
import Theorems.hex_96.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2975
import Theorems.hex_1c.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2976
import Theorems.hex_7a.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2977
import Theorems.hex_05.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2978
import Theorems.hex_1a.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2979
import Theorems.hex_9a.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2980
import Theorems.hex_6e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2981
import Theorems.hex_61.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2982
import Theorems.hex_a8.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2983
import Theorems.hex_71.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2984
import Theorems.hex_23.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2985
import Theorems.hex_a4.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2986
import Theorems.hex_0f.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2987
import Theorems.hex_b7.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2988
import Theorems.hex_ec.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2989
import Theorems.hex_35.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2990
import Theorems.hex_a5.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2991
import Theorems.hex_f2.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2992
import Theorems.hex_6a.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2993
import Theorems.hex_f0.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2994
import Theorems.hex_ea.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2995
import Theorems.hex_20.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2996
import Theorems.hex_56.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2997
import Theorems.hex_cd.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2998
import Theorems.hex_cd.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2999
import Theorems.hex_6b.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50980000 <= b) (hhi : b < 50980500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50980250 : b < 50980250 then
    if h_50980120 : b < 50980120 then
      if h_50980060 : b < 50980060 then
        if h_50980030 : b < 50980030 then
          if h_50980010 : b < 50980010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2951 b hb (by omega) (by omega)
          else
            if h_50980020 : b < 50980020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2953 b hb (by omega) (by omega)
        else
          if h_50980040 : b < 50980040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2954 b hb (by omega) (by omega)
          else
            if h_50980050 : b < 50980050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2956 b hb (by omega) (by omega)
      else
        if h_50980090 : b < 50980090 then
          if h_50980070 : b < 50980070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2957 b hb (by omega) (by omega)
          else
            if h_50980080 : b < 50980080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2959 b hb (by omega) (by omega)
        else
          if h_50980100 : b < 50980100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2960 b hb (by omega) (by omega)
          else
            if h_50980110 : b < 50980110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2962 b hb (by omega) (by omega)
    else
      if h_50980180 : b < 50980180 then
        if h_50980150 : b < 50980150 then
          if h_50980130 : b < 50980130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2963 b hb (by omega) (by omega)
          else
            if h_50980140 : b < 50980140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2965 b hb (by omega) (by omega)
        else
          if h_50980160 : b < 50980160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2966 b hb (by omega) (by omega)
          else
            if h_50980170 : b < 50980170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2968 b hb (by omega) (by omega)
      else
        if h_50980210 : b < 50980210 then
          if h_50980190 : b < 50980190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2969 b hb (by omega) (by omega)
          else
            if h_50980200 : b < 50980200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2971 b hb (by omega) (by omega)
        else
          if h_50980230 : b < 50980230 then
            if h_50980220 : b < 50980220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2973 b hb (by omega) (by omega)
          else
            if h_50980240 : b < 50980240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2975 b hb (by omega) (by omega)
  else
    if h_50980370 : b < 50980370 then
      if h_50980310 : b < 50980310 then
        if h_50980280 : b < 50980280 then
          if h_50980260 : b < 50980260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2976 b hb (by omega) (by omega)
          else
            if h_50980270 : b < 50980270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2978 b hb (by omega) (by omega)
        else
          if h_50980290 : b < 50980290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2979 b hb (by omega) (by omega)
          else
            if h_50980300 : b < 50980300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2981 b hb (by omega) (by omega)
      else
        if h_50980340 : b < 50980340 then
          if h_50980320 : b < 50980320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2982 b hb (by omega) (by omega)
          else
            if h_50980330 : b < 50980330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2984 b hb (by omega) (by omega)
        else
          if h_50980350 : b < 50980350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2985 b hb (by omega) (by omega)
          else
            if h_50980360 : b < 50980360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2987 b hb (by omega) (by omega)
    else
      if h_50980430 : b < 50980430 then
        if h_50980400 : b < 50980400 then
          if h_50980380 : b < 50980380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2988 b hb (by omega) (by omega)
          else
            if h_50980390 : b < 50980390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2990 b hb (by omega) (by omega)
        else
          if h_50980410 : b < 50980410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2991 b hb (by omega) (by omega)
          else
            if h_50980420 : b < 50980420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2993 b hb (by omega) (by omega)
      else
        if h_50980460 : b < 50980460 then
          if h_50980440 : b < 50980440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2994 b hb (by omega) (by omega)
          else
            if h_50980450 : b < 50980450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2996 b hb (by omega) (by omega)
        else
          if h_50980480 : b < 50980480 then
            if h_50980470 : b < 50980470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2998 b hb (by omega) (by omega)
          else
            if h_50980490 : b < 50980490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3000 b hb (by omega) (by omega)
