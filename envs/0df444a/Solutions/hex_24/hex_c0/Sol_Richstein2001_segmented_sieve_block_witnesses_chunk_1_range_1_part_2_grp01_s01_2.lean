-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:50:36.607072+00:00
-- url     : https://prove2.me/submissions/ac39656b-13ab-4e9b-a3a5-5bdd51b34a29

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_47.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0001
import Theorems.hex_7b.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0002
import Theorems.hex_b4.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0003
import Theorems.hex_3f.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0004
import Theorems.hex_2e.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0005
import Theorems.hex_2f.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0006
import Theorems.hex_23.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0007
import Theorems.hex_21.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0008
import Theorems.hex_02.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0009
import Theorems.hex_b4.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0010
import Theorems.hex_39.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0011
import Theorems.hex_1c.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0012
import Theorems.hex_79.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0013
import Theorems.hex_2f.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0014
import Theorems.hex_4b.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0015
import Theorems.hex_8e.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0016
import Theorems.hex_8c.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0017
import Theorems.hex_d7.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0018
import Theorems.hex_84.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0019
import Theorems.hex_92.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0020
import Theorems.hex_7d.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0021
import Theorems.hex_ec.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0022
import Theorems.hex_8f.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0023
import Theorems.hex_5e.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0024
import Theorems.hex_9e.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0025
import Theorems.hex_a6.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0026
import Theorems.hex_7d.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0027
import Theorems.hex_3f.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0028
import Theorems.hex_67.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0029
import Theorems.hex_ce.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0030
import Theorems.hex_81.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0031
import Theorems.hex_e6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0032
import Theorems.hex_53.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0033
import Theorems.hex_61.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0034
import Theorems.hex_17.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0035
import Theorems.hex_43.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0036
import Theorems.hex_14.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0037
import Theorems.hex_99.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0038
import Theorems.hex_43.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0039
import Theorems.hex_7d.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0040
import Theorems.hex_33.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0041
import Theorems.hex_ff.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0042
import Theorems.hex_97.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0043
import Theorems.hex_75.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0044
import Theorems.hex_77.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0045
import Theorems.hex_64.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0046
import Theorems.hex_2f.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0047
import Theorems.hex_c6.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0048
import Theorems.hex_68.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0049
import Theorems.hex_1a.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51000000 <= b) (hhi : b < 51000500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51000250 : b < 51000250 then
    if h_51000120 : b < 51000120 then
      if h_51000060 : b < 51000060 then
        if h_51000030 : b < 51000030 then
          if h_51000010 : b < 51000010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0001 b hb (by omega) (by omega)
          else
            if h_51000020 : b < 51000020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0003 b hb (by omega) (by omega)
        else
          if h_51000040 : b < 51000040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0004 b hb (by omega) (by omega)
          else
            if h_51000050 : b < 51000050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0006 b hb (by omega) (by omega)
      else
        if h_51000090 : b < 51000090 then
          if h_51000070 : b < 51000070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0007 b hb (by omega) (by omega)
          else
            if h_51000080 : b < 51000080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0009 b hb (by omega) (by omega)
        else
          if h_51000100 : b < 51000100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0010 b hb (by omega) (by omega)
          else
            if h_51000110 : b < 51000110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0012 b hb (by omega) (by omega)
    else
      if h_51000180 : b < 51000180 then
        if h_51000150 : b < 51000150 then
          if h_51000130 : b < 51000130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0013 b hb (by omega) (by omega)
          else
            if h_51000140 : b < 51000140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0015 b hb (by omega) (by omega)
        else
          if h_51000160 : b < 51000160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0016 b hb (by omega) (by omega)
          else
            if h_51000170 : b < 51000170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0018 b hb (by omega) (by omega)
      else
        if h_51000210 : b < 51000210 then
          if h_51000190 : b < 51000190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0019 b hb (by omega) (by omega)
          else
            if h_51000200 : b < 51000200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0021 b hb (by omega) (by omega)
        else
          if h_51000230 : b < 51000230 then
            if h_51000220 : b < 51000220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0023 b hb (by omega) (by omega)
          else
            if h_51000240 : b < 51000240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0025 b hb (by omega) (by omega)
  else
    if h_51000370 : b < 51000370 then
      if h_51000310 : b < 51000310 then
        if h_51000280 : b < 51000280 then
          if h_51000260 : b < 51000260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0026 b hb (by omega) (by omega)
          else
            if h_51000270 : b < 51000270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0028 b hb (by omega) (by omega)
        else
          if h_51000290 : b < 51000290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0029 b hb (by omega) (by omega)
          else
            if h_51000300 : b < 51000300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0031 b hb (by omega) (by omega)
      else
        if h_51000340 : b < 51000340 then
          if h_51000320 : b < 51000320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0032 b hb (by omega) (by omega)
          else
            if h_51000330 : b < 51000330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0034 b hb (by omega) (by omega)
        else
          if h_51000350 : b < 51000350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0035 b hb (by omega) (by omega)
          else
            if h_51000360 : b < 51000360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0037 b hb (by omega) (by omega)
    else
      if h_51000430 : b < 51000430 then
        if h_51000400 : b < 51000400 then
          if h_51000380 : b < 51000380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0038 b hb (by omega) (by omega)
          else
            if h_51000390 : b < 51000390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0040 b hb (by omega) (by omega)
        else
          if h_51000410 : b < 51000410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0041 b hb (by omega) (by omega)
          else
            if h_51000420 : b < 51000420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0043 b hb (by omega) (by omega)
      else
        if h_51000460 : b < 51000460 then
          if h_51000440 : b < 51000440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0044 b hb (by omega) (by omega)
          else
            if h_51000450 : b < 51000450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0046 b hb (by omega) (by omega)
        else
          if h_51000480 : b < 51000480 then
            if h_51000470 : b < 51000470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0048 b hb (by omega) (by omega)
          else
            if h_51000490 : b < 51000490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0050 b hb (by omega) (by omega)
