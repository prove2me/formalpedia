-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:08:21.359349+00:00
-- url     : https://prove2.me/submissions/b721dfc3-9afe-4935-af85-b687ed90bd0f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c6.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s01
import Theorems.hex_71.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s02
import Theorems.hex_09.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s03
import Theorems.hex_8a.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s04
import Theorems.hex_c9.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s05
import Theorems.hex_2c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s06
import Theorems.hex_07.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s07
import Theorems.hex_9f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s08
import Theorems.hex_6f.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s09
import Theorems.hex_59.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s10
import Theorems.hex_b1.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s11
import Theorems.hex_6b.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s12
import Theorems.hex_3f.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s13
import Theorems.hex_af.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s14
import Theorems.hex_d1.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s15
import Theorems.hex_43.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s16
import Theorems.hex_16.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s17
import Theorems.hex_cd.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s18
import Theorems.hex_2b.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s19
import Theorems.hex_3f.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s20
import Theorems.hex_87.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s21
import Theorems.hex_92.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s22
import Theorems.hex_48.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s23
import Theorems.hex_86.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s24
import Theorems.hex_5e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s25
import Theorems.hex_8e.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s26
import Theorems.hex_41.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s27
import Theorems.hex_d5.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s28
import Theorems.hex_ae.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s29
import Theorems.hex_2a.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s30
import Theorems.hex_fd.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s31
import Theorems.hex_66.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s32
import Theorems.hex_d9.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s33
import Theorems.hex_d5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s34
import Theorems.hex_2a.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s35
import Theorems.hex_ca.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s36
import Theorems.hex_c4.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s37
import Theorems.hex_2a.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s38
import Theorems.hex_00.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s39
import Theorems.hex_eb.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s40
import Theorems.hex_0d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s41
import Theorems.hex_c2.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s42
import Theorems.hex_0d.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s43
import Theorems.hex_d0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s44
import Theorems.hex_46.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s45
import Theorems.hex_d5.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s46
import Theorems.hex_f0.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s47
import Theorems.hex_d8.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s48
import Theorems.hex_66.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s49
import Theorems.hex_b7.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s50
import Theorems.hex_10.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s51
import Theorems.hex_e3.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s52
import Theorems.hex_4c.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s53
import Theorems.hex_28.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s54
import Theorems.hex_ff.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s55
import Theorems.hex_c4.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s56
import Theorems.hex_5c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s57
import Theorems.hex_68.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s58
import Theorems.hex_ed.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s59
import Theorems.hex_8a.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s60
import Theorems.hex_fe.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s61
import Theorems.hex_61.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s62
import Theorems.hex_12.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s63
import Theorems.hex_1b.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s64
import Theorems.hex_a1.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s65
import Theorems.hex_76.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s66
import Theorems.hex_f9.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s67
import Theorems.hex_d4.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s68
import Theorems.hex_6d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s69
import Theorems.hex_ef.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s70
import Theorems.hex_f6.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s71
import Theorems.hex_1e.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s72
import Theorems.hex_fc.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s73
import Theorems.hex_00.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s74
import Theorems.hex_d8.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s75
import Theorems.hex_38.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s76
import Theorems.hex_52.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s77
import Theorems.hex_24.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s78
import Theorems.hex_d9.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s79
import Theorems.hex_a3.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s80

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51720000 <= b) (hhi : b < 51760000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51740000 : b < 51740000 then
    if h_51730000 : b < 51730000 then
      if h_51725000 : b < 51725000 then
        if h_51722500 : b < 51722500 then
          if h_51721000 : b < 51721000 then
            if h_51720500 : b < 51720500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s01 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s02 b hb (by omega) (by omega)
          else
            if h_51721500 : b < 51721500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s03 b hb (by omega) (by omega)
            else
              if h_51722000 : b < 51722000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s04 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s05 b hb (by omega) (by omega)
        else
          if h_51723500 : b < 51723500 then
            if h_51723000 : b < 51723000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s06 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s07 b hb (by omega) (by omega)
          else
            if h_51724000 : b < 51724000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s08 b hb (by omega) (by omega)
            else
              if h_51724500 : b < 51724500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s09 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s10 b hb (by omega) (by omega)
      else
        if h_51727500 : b < 51727500 then
          if h_51726000 : b < 51726000 then
            if h_51725500 : b < 51725500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s11 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s12 b hb (by omega) (by omega)
          else
            if h_51726500 : b < 51726500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s13 b hb (by omega) (by omega)
            else
              if h_51727000 : b < 51727000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s15 b hb (by omega) (by omega)
        else
          if h_51728500 : b < 51728500 then
            if h_51728000 : b < 51728000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s16 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s17 b hb (by omega) (by omega)
          else
            if h_51729000 : b < 51729000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s18 b hb (by omega) (by omega)
            else
              if h_51729500 : b < 51729500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s19 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s20 b hb (by omega) (by omega)
    else
      if h_51735000 : b < 51735000 then
        if h_51732500 : b < 51732500 then
          if h_51731000 : b < 51731000 then
            if h_51730500 : b < 51730500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s21 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s22 b hb (by omega) (by omega)
          else
            if h_51731500 : b < 51731500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s23 b hb (by omega) (by omega)
            else
              if h_51732000 : b < 51732000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s24 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s25 b hb (by omega) (by omega)
        else
          if h_51733500 : b < 51733500 then
            if h_51733000 : b < 51733000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s26 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s27 b hb (by omega) (by omega)
          else
            if h_51734000 : b < 51734000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s28 b hb (by omega) (by omega)
            else
              if h_51734500 : b < 51734500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s30 b hb (by omega) (by omega)
      else
        if h_51737500 : b < 51737500 then
          if h_51736000 : b < 51736000 then
            if h_51735500 : b < 51735500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s31 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s32 b hb (by omega) (by omega)
          else
            if h_51736500 : b < 51736500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s33 b hb (by omega) (by omega)
            else
              if h_51737000 : b < 51737000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s34 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s35 b hb (by omega) (by omega)
        else
          if h_51738500 : b < 51738500 then
            if h_51738000 : b < 51738000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s36 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s37 b hb (by omega) (by omega)
          else
            if h_51739000 : b < 51739000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s38 b hb (by omega) (by omega)
            else
              if h_51739500 : b < 51739500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s39 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s40 b hb (by omega) (by omega)
  else
    if h_51750000 : b < 51750000 then
      if h_51745000 : b < 51745000 then
        if h_51742500 : b < 51742500 then
          if h_51741000 : b < 51741000 then
            if h_51740500 : b < 51740500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s41 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s42 b hb (by omega) (by omega)
          else
            if h_51741500 : b < 51741500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s43 b hb (by omega) (by omega)
            else
              if h_51742000 : b < 51742000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s45 b hb (by omega) (by omega)
        else
          if h_51743500 : b < 51743500 then
            if h_51743000 : b < 51743000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s46 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s47 b hb (by omega) (by omega)
          else
            if h_51744000 : b < 51744000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s48 b hb (by omega) (by omega)
            else
              if h_51744500 : b < 51744500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s49 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s50 b hb (by omega) (by omega)
      else
        if h_51747500 : b < 51747500 then
          if h_51746000 : b < 51746000 then
            if h_51745500 : b < 51745500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s51 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s52 b hb (by omega) (by omega)
          else
            if h_51746500 : b < 51746500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s53 b hb (by omega) (by omega)
            else
              if h_51747000 : b < 51747000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s55 b hb (by omega) (by omega)
        else
          if h_51748500 : b < 51748500 then
            if h_51748000 : b < 51748000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s56 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s57 b hb (by omega) (by omega)
          else
            if h_51749000 : b < 51749000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s58 b hb (by omega) (by omega)
            else
              if h_51749500 : b < 51749500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s59 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s60 b hb (by omega) (by omega)
    else
      if h_51755000 : b < 51755000 then
        if h_51752500 : b < 51752500 then
          if h_51751000 : b < 51751000 then
            if h_51750500 : b < 51750500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s61 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s62 b hb (by omega) (by omega)
          else
            if h_51751500 : b < 51751500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s63 b hb (by omega) (by omega)
            else
              if h_51752000 : b < 51752000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s64 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s65 b hb (by omega) (by omega)
        else
          if h_51753500 : b < 51753500 then
            if h_51753000 : b < 51753000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s66 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s67 b hb (by omega) (by omega)
          else
            if h_51754000 : b < 51754000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s68 b hb (by omega) (by omega)
            else
              if h_51754500 : b < 51754500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s70 b hb (by omega) (by omega)
      else
        if h_51757500 : b < 51757500 then
          if h_51756000 : b < 51756000 then
            if h_51755500 : b < 51755500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s71 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s72 b hb (by omega) (by omega)
          else
            if h_51756500 : b < 51756500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s73 b hb (by omega) (by omega)
            else
              if h_51757000 : b < 51757000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s74 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s75 b hb (by omega) (by omega)
        else
          if h_51758500 : b < 51758500 then
            if h_51758000 : b < 51758000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s76 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s77 b hb (by omega) (by omega)
          else
            if h_51759000 : b < 51759000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s78 b hb (by omega) (by omega)
            else
              if h_51759500 : b < 51759500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s80 b hb (by omega) (by omega)
