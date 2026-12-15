-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s59
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:59:26.682686+00:00
-- url     : https://prove2.me/submissions/256afc04-1638-4bf2-9722-a6e7d36457d1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e7.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2901
import Theorems.hex_a7.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2902
import Theorems.hex_a6.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2903
import Theorems.hex_8a.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2904
import Theorems.hex_46.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2905
import Theorems.hex_0c.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2906
import Theorems.hex_cd.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2907
import Theorems.hex_56.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2908
import Theorems.hex_09.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2909
import Theorems.hex_a5.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2910
import Theorems.hex_d0.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2911
import Theorems.hex_b6.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2912
import Theorems.hex_36.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2913
import Theorems.hex_98.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2914
import Theorems.hex_2a.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2915
import Theorems.hex_cc.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2916
import Theorems.hex_22.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2917
import Theorems.hex_46.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2918
import Theorems.hex_1a.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2919
import Theorems.hex_e6.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2920
import Theorems.hex_08.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2921
import Theorems.hex_36.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2922
import Theorems.hex_ab.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2923
import Theorems.hex_98.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2924
import Theorems.hex_d6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2925
import Theorems.hex_89.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2926
import Theorems.hex_6c.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2927
import Theorems.hex_7d.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2928
import Theorems.hex_0e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2929
import Theorems.hex_86.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2930
import Theorems.hex_36.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2931
import Theorems.hex_8c.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2932
import Theorems.hex_7e.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2933
import Theorems.hex_a9.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2934
import Theorems.hex_00.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2935
import Theorems.hex_5b.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2936
import Theorems.hex_7d.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2937
import Theorems.hex_ca.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2938
import Theorems.hex_00.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2939
import Theorems.hex_ba.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2940
import Theorems.hex_73.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2941
import Theorems.hex_03.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2942
import Theorems.hex_e2.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2943
import Theorems.hex_5a.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2944
import Theorems.hex_bc.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2945
import Theorems.hex_fd.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2946
import Theorems.hex_e6.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2947
import Theorems.hex_b9.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2948
import Theorems.hex_a3.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2949
import Theorems.hex_43.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51789000 <= b) (hhi : b < 51789500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51789250 : b < 51789250 then
    if h_51789120 : b < 51789120 then
      if h_51789060 : b < 51789060 then
        if h_51789030 : b < 51789030 then
          if h_51789010 : b < 51789010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2901 b hb (by omega) (by omega)
          else
            if h_51789020 : b < 51789020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2903 b hb (by omega) (by omega)
        else
          if h_51789040 : b < 51789040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2904 b hb (by omega) (by omega)
          else
            if h_51789050 : b < 51789050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2906 b hb (by omega) (by omega)
      else
        if h_51789090 : b < 51789090 then
          if h_51789070 : b < 51789070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2907 b hb (by omega) (by omega)
          else
            if h_51789080 : b < 51789080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2909 b hb (by omega) (by omega)
        else
          if h_51789100 : b < 51789100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2910 b hb (by omega) (by omega)
          else
            if h_51789110 : b < 51789110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2912 b hb (by omega) (by omega)
    else
      if h_51789180 : b < 51789180 then
        if h_51789150 : b < 51789150 then
          if h_51789130 : b < 51789130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2913 b hb (by omega) (by omega)
          else
            if h_51789140 : b < 51789140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2915 b hb (by omega) (by omega)
        else
          if h_51789160 : b < 51789160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2916 b hb (by omega) (by omega)
          else
            if h_51789170 : b < 51789170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2918 b hb (by omega) (by omega)
      else
        if h_51789210 : b < 51789210 then
          if h_51789190 : b < 51789190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2919 b hb (by omega) (by omega)
          else
            if h_51789200 : b < 51789200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2921 b hb (by omega) (by omega)
        else
          if h_51789230 : b < 51789230 then
            if h_51789220 : b < 51789220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2923 b hb (by omega) (by omega)
          else
            if h_51789240 : b < 51789240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2925 b hb (by omega) (by omega)
  else
    if h_51789370 : b < 51789370 then
      if h_51789310 : b < 51789310 then
        if h_51789280 : b < 51789280 then
          if h_51789260 : b < 51789260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2926 b hb (by omega) (by omega)
          else
            if h_51789270 : b < 51789270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2928 b hb (by omega) (by omega)
        else
          if h_51789290 : b < 51789290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2929 b hb (by omega) (by omega)
          else
            if h_51789300 : b < 51789300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2931 b hb (by omega) (by omega)
      else
        if h_51789340 : b < 51789340 then
          if h_51789320 : b < 51789320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2932 b hb (by omega) (by omega)
          else
            if h_51789330 : b < 51789330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2934 b hb (by omega) (by omega)
        else
          if h_51789350 : b < 51789350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2935 b hb (by omega) (by omega)
          else
            if h_51789360 : b < 51789360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2937 b hb (by omega) (by omega)
    else
      if h_51789430 : b < 51789430 then
        if h_51789400 : b < 51789400 then
          if h_51789380 : b < 51789380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2938 b hb (by omega) (by omega)
          else
            if h_51789390 : b < 51789390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2940 b hb (by omega) (by omega)
        else
          if h_51789410 : b < 51789410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2941 b hb (by omega) (by omega)
          else
            if h_51789420 : b < 51789420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2943 b hb (by omega) (by omega)
      else
        if h_51789460 : b < 51789460 then
          if h_51789440 : b < 51789440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2944 b hb (by omega) (by omega)
          else
            if h_51789450 : b < 51789450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2946 b hb (by omega) (by omega)
        else
          if h_51789480 : b < 51789480 then
            if h_51789470 : b < 51789470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2948 b hb (by omega) (by omega)
          else
            if h_51789490 : b < 51789490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2950 b hb (by omega) (by omega)
