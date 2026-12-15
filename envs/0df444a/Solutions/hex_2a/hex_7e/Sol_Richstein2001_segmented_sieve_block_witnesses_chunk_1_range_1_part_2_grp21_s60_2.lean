-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s60
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:04.673188+00:00
-- url     : https://prove2.me/submissions/2bcd50f5-81e0-4d30-b0be-6338dbc9555a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_08.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2951
import Theorems.hex_71.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2952
import Theorems.hex_4a.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2953
import Theorems.hex_93.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2954
import Theorems.hex_0c.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2955
import Theorems.hex_71.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2956
import Theorems.hex_b9.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2957
import Theorems.hex_03.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2958
import Theorems.hex_64.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2959
import Theorems.hex_56.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2960
import Theorems.hex_49.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2961
import Theorems.hex_b8.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2962
import Theorems.hex_ab.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2963
import Theorems.hex_b4.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2964
import Theorems.hex_6e.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2965
import Theorems.hex_9a.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2966
import Theorems.hex_a0.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2967
import Theorems.hex_5e.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2968
import Theorems.hex_2c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2969
import Theorems.hex_14.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2970
import Theorems.hex_68.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2971
import Theorems.hex_c5.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2972
import Theorems.hex_b9.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2973
import Theorems.hex_c3.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2974
import Theorems.hex_ec.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2975
import Theorems.hex_da.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2976
import Theorems.hex_39.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2977
import Theorems.hex_82.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2978
import Theorems.hex_f9.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2979
import Theorems.hex_f5.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2980
import Theorems.hex_cc.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2981
import Theorems.hex_de.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2982
import Theorems.hex_f5.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2983
import Theorems.hex_de.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2984
import Theorems.hex_c6.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2985
import Theorems.hex_9f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2986
import Theorems.hex_33.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2987
import Theorems.hex_3e.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2988
import Theorems.hex_1c.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2989
import Theorems.hex_42.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2990
import Theorems.hex_5b.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2991
import Theorems.hex_ae.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2992
import Theorems.hex_62.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2993
import Theorems.hex_74.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2994
import Theorems.hex_3d.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2995
import Theorems.hex_49.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2996
import Theorems.hex_bf.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2997
import Theorems.hex_09.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2998
import Theorems.hex_38.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2999
import Theorems.hex_06.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51829500 <= b) (hhi : b < 51830000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51829750 : b < 51829750 then
    if h_51829620 : b < 51829620 then
      if h_51829560 : b < 51829560 then
        if h_51829530 : b < 51829530 then
          if h_51829510 : b < 51829510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2951 b hb (by omega) (by omega)
          else
            if h_51829520 : b < 51829520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2953 b hb (by omega) (by omega)
        else
          if h_51829540 : b < 51829540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2954 b hb (by omega) (by omega)
          else
            if h_51829550 : b < 51829550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2956 b hb (by omega) (by omega)
      else
        if h_51829590 : b < 51829590 then
          if h_51829570 : b < 51829570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2957 b hb (by omega) (by omega)
          else
            if h_51829580 : b < 51829580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2959 b hb (by omega) (by omega)
        else
          if h_51829600 : b < 51829600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2960 b hb (by omega) (by omega)
          else
            if h_51829610 : b < 51829610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2962 b hb (by omega) (by omega)
    else
      if h_51829680 : b < 51829680 then
        if h_51829650 : b < 51829650 then
          if h_51829630 : b < 51829630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2963 b hb (by omega) (by omega)
          else
            if h_51829640 : b < 51829640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2965 b hb (by omega) (by omega)
        else
          if h_51829660 : b < 51829660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2966 b hb (by omega) (by omega)
          else
            if h_51829670 : b < 51829670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2968 b hb (by omega) (by omega)
      else
        if h_51829710 : b < 51829710 then
          if h_51829690 : b < 51829690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2969 b hb (by omega) (by omega)
          else
            if h_51829700 : b < 51829700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2971 b hb (by omega) (by omega)
        else
          if h_51829730 : b < 51829730 then
            if h_51829720 : b < 51829720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2973 b hb (by omega) (by omega)
          else
            if h_51829740 : b < 51829740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2975 b hb (by omega) (by omega)
  else
    if h_51829870 : b < 51829870 then
      if h_51829810 : b < 51829810 then
        if h_51829780 : b < 51829780 then
          if h_51829760 : b < 51829760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2976 b hb (by omega) (by omega)
          else
            if h_51829770 : b < 51829770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2978 b hb (by omega) (by omega)
        else
          if h_51829790 : b < 51829790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2979 b hb (by omega) (by omega)
          else
            if h_51829800 : b < 51829800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2981 b hb (by omega) (by omega)
      else
        if h_51829840 : b < 51829840 then
          if h_51829820 : b < 51829820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2982 b hb (by omega) (by omega)
          else
            if h_51829830 : b < 51829830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2984 b hb (by omega) (by omega)
        else
          if h_51829850 : b < 51829850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2985 b hb (by omega) (by omega)
          else
            if h_51829860 : b < 51829860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2987 b hb (by omega) (by omega)
    else
      if h_51829930 : b < 51829930 then
        if h_51829900 : b < 51829900 then
          if h_51829880 : b < 51829880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2988 b hb (by omega) (by omega)
          else
            if h_51829890 : b < 51829890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2990 b hb (by omega) (by omega)
        else
          if h_51829910 : b < 51829910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2991 b hb (by omega) (by omega)
          else
            if h_51829920 : b < 51829920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2993 b hb (by omega) (by omega)
      else
        if h_51829960 : b < 51829960 then
          if h_51829940 : b < 51829940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2994 b hb (by omega) (by omega)
          else
            if h_51829950 : b < 51829950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2996 b hb (by omega) (by omega)
        else
          if h_51829980 : b < 51829980 then
            if h_51829970 : b < 51829970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2998 b hb (by omega) (by omega)
          else
            if h_51829990 : b < 51829990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3000 b hb (by omega) (by omega)
