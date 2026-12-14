-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:01:21.214731+00:00
-- url     : https://prove2.me/submissions/cb2fdc7b-96e5-4d28-b76e-24732db85386

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c5.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3001
import Theorems.hex_34.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3002
import Theorems.hex_71.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3003
import Theorems.hex_79.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3004
import Theorems.hex_1c.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3005
import Theorems.hex_23.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3006
import Theorems.hex_68.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3007
import Theorems.hex_32.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3008
import Theorems.hex_21.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3009
import Theorems.hex_43.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3010
import Theorems.hex_b1.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3011
import Theorems.hex_d3.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3012
import Theorems.hex_ed.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3013
import Theorems.hex_62.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3014
import Theorems.hex_41.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3015
import Theorems.hex_8c.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3016
import Theorems.hex_c5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3017
import Theorems.hex_0f.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3018
import Theorems.hex_07.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3019
import Theorems.hex_ef.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3020
import Theorems.hex_12.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3021
import Theorems.hex_9a.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3022
import Theorems.hex_06.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3023
import Theorems.hex_70.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3024
import Theorems.hex_8b.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3025
import Theorems.hex_ef.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3026
import Theorems.hex_df.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3027
import Theorems.hex_c6.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3028
import Theorems.hex_f0.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3029
import Theorems.hex_93.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3030
import Theorems.hex_a0.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3031
import Theorems.hex_55.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3032
import Theorems.hex_2c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3033
import Theorems.hex_06.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3034
import Theorems.hex_3a.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3035
import Theorems.hex_a9.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3036
import Theorems.hex_a9.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3037
import Theorems.hex_19.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3038
import Theorems.hex_2f.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3039
import Theorems.hex_40.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3040
import Theorems.hex_94.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3041
import Theorems.hex_39.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3042
import Theorems.hex_ff.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3043
import Theorems.hex_4e.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3044
import Theorems.hex_61.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3045
import Theorems.hex_03.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3046
import Theorems.hex_22.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3047
import Theorems.hex_c6.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3048
import Theorems.hex_b5.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3049
import Theorems.hex_69.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51190000 <= b) (hhi : b < 51190500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51190250 : b < 51190250 then
    if h_51190120 : b < 51190120 then
      if h_51190060 : b < 51190060 then
        if h_51190030 : b < 51190030 then
          if h_51190010 : b < 51190010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3001 b hb (by omega) (by omega)
          else
            if h_51190020 : b < 51190020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3003 b hb (by omega) (by omega)
        else
          if h_51190040 : b < 51190040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3004 b hb (by omega) (by omega)
          else
            if h_51190050 : b < 51190050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3006 b hb (by omega) (by omega)
      else
        if h_51190090 : b < 51190090 then
          if h_51190070 : b < 51190070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3007 b hb (by omega) (by omega)
          else
            if h_51190080 : b < 51190080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3009 b hb (by omega) (by omega)
        else
          if h_51190100 : b < 51190100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3010 b hb (by omega) (by omega)
          else
            if h_51190110 : b < 51190110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3012 b hb (by omega) (by omega)
    else
      if h_51190180 : b < 51190180 then
        if h_51190150 : b < 51190150 then
          if h_51190130 : b < 51190130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3013 b hb (by omega) (by omega)
          else
            if h_51190140 : b < 51190140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3015 b hb (by omega) (by omega)
        else
          if h_51190160 : b < 51190160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3016 b hb (by omega) (by omega)
          else
            if h_51190170 : b < 51190170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3018 b hb (by omega) (by omega)
      else
        if h_51190210 : b < 51190210 then
          if h_51190190 : b < 51190190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3019 b hb (by omega) (by omega)
          else
            if h_51190200 : b < 51190200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3021 b hb (by omega) (by omega)
        else
          if h_51190230 : b < 51190230 then
            if h_51190220 : b < 51190220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3023 b hb (by omega) (by omega)
          else
            if h_51190240 : b < 51190240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3025 b hb (by omega) (by omega)
  else
    if h_51190370 : b < 51190370 then
      if h_51190310 : b < 51190310 then
        if h_51190280 : b < 51190280 then
          if h_51190260 : b < 51190260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3026 b hb (by omega) (by omega)
          else
            if h_51190270 : b < 51190270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3028 b hb (by omega) (by omega)
        else
          if h_51190290 : b < 51190290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3029 b hb (by omega) (by omega)
          else
            if h_51190300 : b < 51190300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3031 b hb (by omega) (by omega)
      else
        if h_51190340 : b < 51190340 then
          if h_51190320 : b < 51190320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3032 b hb (by omega) (by omega)
          else
            if h_51190330 : b < 51190330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3034 b hb (by omega) (by omega)
        else
          if h_51190350 : b < 51190350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3035 b hb (by omega) (by omega)
          else
            if h_51190360 : b < 51190360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3037 b hb (by omega) (by omega)
    else
      if h_51190430 : b < 51190430 then
        if h_51190400 : b < 51190400 then
          if h_51190380 : b < 51190380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3038 b hb (by omega) (by omega)
          else
            if h_51190390 : b < 51190390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3040 b hb (by omega) (by omega)
        else
          if h_51190410 : b < 51190410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3041 b hb (by omega) (by omega)
          else
            if h_51190420 : b < 51190420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3043 b hb (by omega) (by omega)
      else
        if h_51190460 : b < 51190460 then
          if h_51190440 : b < 51190440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3044 b hb (by omega) (by omega)
          else
            if h_51190450 : b < 51190450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3046 b hb (by omega) (by omega)
        else
          if h_51190480 : b < 51190480 then
            if h_51190470 : b < 51190470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3048 b hb (by omega) (by omega)
          else
            if h_51190490 : b < 51190490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3050 b hb (by omega) (by omega)
