-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:32:48.128157+00:00
-- url     : https://prove2.me/submissions/31eeb329-4474-4bd4-b634-6f75ce67b685

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f9.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4001
import Theorems.hex_b0.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4002
import Theorems.hex_4a.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4003
import Theorems.hex_2c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4004
import Theorems.hex_6f.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4005
import Theorems.hex_4d.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4006
import Theorems.hex_9d.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4007
import Theorems.hex_f8.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4008
import Theorems.hex_2f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4009
import Theorems.hex_8e.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4010
import Theorems.hex_9b.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4011
import Theorems.hex_5a.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4012
import Theorems.hex_d8.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4013
import Theorems.hex_2e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4014
import Theorems.hex_8c.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4015
import Theorems.hex_a2.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4016
import Theorems.hex_c0.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4017
import Theorems.hex_9d.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4018
import Theorems.hex_30.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4019
import Theorems.hex_3d.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4020
import Theorems.hex_f2.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4021
import Theorems.hex_38.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4022
import Theorems.hex_64.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4023
import Theorems.hex_4b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4024
import Theorems.hex_e8.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4025
import Theorems.hex_86.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4026
import Theorems.hex_f3.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4027
import Theorems.hex_72.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4028
import Theorems.hex_2c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4029
import Theorems.hex_e2.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4030
import Theorems.hex_7b.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4031
import Theorems.hex_1f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4032
import Theorems.hex_48.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4033
import Theorems.hex_43.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4034
import Theorems.hex_db.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4035
import Theorems.hex_5b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4036
import Theorems.hex_e4.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4037
import Theorems.hex_16.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4038
import Theorems.hex_34.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4039
import Theorems.hex_da.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4040
import Theorems.hex_2e.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4041
import Theorems.hex_72.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4042
import Theorems.hex_a1.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4043
import Theorems.hex_45.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4044
import Theorems.hex_c8.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4045
import Theorems.hex_3e.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4046
import Theorems.hex_2f.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4047
import Theorems.hex_d6.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4048
import Theorems.hex_78.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4049
import Theorems.hex_4b.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50743000 <= b) (hhi : b < 50743500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50743250 : b < 50743250 then
    if h_50743120 : b < 50743120 then
      if h_50743060 : b < 50743060 then
        if h_50743030 : b < 50743030 then
          if h_50743010 : b < 50743010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4001 b hb (by omega) (by omega)
          else
            if h_50743020 : b < 50743020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4003 b hb (by omega) (by omega)
        else
          if h_50743040 : b < 50743040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4004 b hb (by omega) (by omega)
          else
            if h_50743050 : b < 50743050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4006 b hb (by omega) (by omega)
      else
        if h_50743090 : b < 50743090 then
          if h_50743070 : b < 50743070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4007 b hb (by omega) (by omega)
          else
            if h_50743080 : b < 50743080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4009 b hb (by omega) (by omega)
        else
          if h_50743100 : b < 50743100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4010 b hb (by omega) (by omega)
          else
            if h_50743110 : b < 50743110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4012 b hb (by omega) (by omega)
    else
      if h_50743180 : b < 50743180 then
        if h_50743150 : b < 50743150 then
          if h_50743130 : b < 50743130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4013 b hb (by omega) (by omega)
          else
            if h_50743140 : b < 50743140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4015 b hb (by omega) (by omega)
        else
          if h_50743160 : b < 50743160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4016 b hb (by omega) (by omega)
          else
            if h_50743170 : b < 50743170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4018 b hb (by omega) (by omega)
      else
        if h_50743210 : b < 50743210 then
          if h_50743190 : b < 50743190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4019 b hb (by omega) (by omega)
          else
            if h_50743200 : b < 50743200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4021 b hb (by omega) (by omega)
        else
          if h_50743230 : b < 50743230 then
            if h_50743220 : b < 50743220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4023 b hb (by omega) (by omega)
          else
            if h_50743240 : b < 50743240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4025 b hb (by omega) (by omega)
  else
    if h_50743370 : b < 50743370 then
      if h_50743310 : b < 50743310 then
        if h_50743280 : b < 50743280 then
          if h_50743260 : b < 50743260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4026 b hb (by omega) (by omega)
          else
            if h_50743270 : b < 50743270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4028 b hb (by omega) (by omega)
        else
          if h_50743290 : b < 50743290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4029 b hb (by omega) (by omega)
          else
            if h_50743300 : b < 50743300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4031 b hb (by omega) (by omega)
      else
        if h_50743340 : b < 50743340 then
          if h_50743320 : b < 50743320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4032 b hb (by omega) (by omega)
          else
            if h_50743330 : b < 50743330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4034 b hb (by omega) (by omega)
        else
          if h_50743350 : b < 50743350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4035 b hb (by omega) (by omega)
          else
            if h_50743360 : b < 50743360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4037 b hb (by omega) (by omega)
    else
      if h_50743430 : b < 50743430 then
        if h_50743400 : b < 50743400 then
          if h_50743380 : b < 50743380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4038 b hb (by omega) (by omega)
          else
            if h_50743390 : b < 50743390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4040 b hb (by omega) (by omega)
        else
          if h_50743410 : b < 50743410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4041 b hb (by omega) (by omega)
          else
            if h_50743420 : b < 50743420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4043 b hb (by omega) (by omega)
      else
        if h_50743460 : b < 50743460 then
          if h_50743440 : b < 50743440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4044 b hb (by omega) (by omega)
          else
            if h_50743450 : b < 50743450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4046 b hb (by omega) (by omega)
        else
          if h_50743480 : b < 50743480 then
            if h_50743470 : b < 50743470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4048 b hb (by omega) (by omega)
          else
            if h_50743490 : b < 50743490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k4050 b hb (by omega) (by omega)
