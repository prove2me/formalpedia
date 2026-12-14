-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:19:50.578014+00:00
-- url     : https://prove2.me/submissions/e313eb6a-bcb5-476e-b307-d4e369cfcd68

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b1.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0101
import Theorems.hex_01.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0102
import Theorems.hex_4a.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0103
import Theorems.hex_7d.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0104
import Theorems.hex_a7.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0105
import Theorems.hex_9c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0106
import Theorems.hex_b2.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0107
import Theorems.hex_c9.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0108
import Theorems.hex_41.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0109
import Theorems.hex_fe.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0110
import Theorems.hex_df.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0111
import Theorems.hex_fe.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0112
import Theorems.hex_e9.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0113
import Theorems.hex_6f.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0114
import Theorems.hex_ae.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0115
import Theorems.hex_1b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0116
import Theorems.hex_30.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0117
import Theorems.hex_0a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0118
import Theorems.hex_06.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0119
import Theorems.hex_df.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0120
import Theorems.hex_4e.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0121
import Theorems.hex_7b.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0122
import Theorems.hex_40.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0123
import Theorems.hex_a0.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0124
import Theorems.hex_12.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0125
import Theorems.hex_af.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0126
import Theorems.hex_c7.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0127
import Theorems.hex_fb.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0128
import Theorems.hex_44.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0129
import Theorems.hex_b1.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0130
import Theorems.hex_0f.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0131
import Theorems.hex_4e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0132
import Theorems.hex_52.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0133
import Theorems.hex_5e.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0134
import Theorems.hex_71.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0135
import Theorems.hex_49.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0136
import Theorems.hex_e1.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0137
import Theorems.hex_57.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0138
import Theorems.hex_a1.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0139
import Theorems.hex_15.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0140
import Theorems.hex_c0.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0141
import Theorems.hex_ef.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0142
import Theorems.hex_cb.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0143
import Theorems.hex_fe.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0144
import Theorems.hex_3b.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0145
import Theorems.hex_fe.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0146
import Theorems.hex_5a.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0147
import Theorems.hex_70.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0148
import Theorems.hex_dc.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0149
import Theorems.hex_1f.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51401000 <= b) (hhi : b < 51401500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51401250 : b < 51401250 then
    if h_51401120 : b < 51401120 then
      if h_51401060 : b < 51401060 then
        if h_51401030 : b < 51401030 then
          if h_51401010 : b < 51401010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0101 b hb (by omega) (by omega)
          else
            if h_51401020 : b < 51401020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0103 b hb (by omega) (by omega)
        else
          if h_51401040 : b < 51401040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0104 b hb (by omega) (by omega)
          else
            if h_51401050 : b < 51401050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0106 b hb (by omega) (by omega)
      else
        if h_51401090 : b < 51401090 then
          if h_51401070 : b < 51401070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0107 b hb (by omega) (by omega)
          else
            if h_51401080 : b < 51401080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0109 b hb (by omega) (by omega)
        else
          if h_51401100 : b < 51401100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0110 b hb (by omega) (by omega)
          else
            if h_51401110 : b < 51401110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0112 b hb (by omega) (by omega)
    else
      if h_51401180 : b < 51401180 then
        if h_51401150 : b < 51401150 then
          if h_51401130 : b < 51401130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0113 b hb (by omega) (by omega)
          else
            if h_51401140 : b < 51401140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0115 b hb (by omega) (by omega)
        else
          if h_51401160 : b < 51401160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0116 b hb (by omega) (by omega)
          else
            if h_51401170 : b < 51401170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0118 b hb (by omega) (by omega)
      else
        if h_51401210 : b < 51401210 then
          if h_51401190 : b < 51401190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0119 b hb (by omega) (by omega)
          else
            if h_51401200 : b < 51401200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0121 b hb (by omega) (by omega)
        else
          if h_51401230 : b < 51401230 then
            if h_51401220 : b < 51401220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0123 b hb (by omega) (by omega)
          else
            if h_51401240 : b < 51401240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0125 b hb (by omega) (by omega)
  else
    if h_51401370 : b < 51401370 then
      if h_51401310 : b < 51401310 then
        if h_51401280 : b < 51401280 then
          if h_51401260 : b < 51401260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0126 b hb (by omega) (by omega)
          else
            if h_51401270 : b < 51401270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0128 b hb (by omega) (by omega)
        else
          if h_51401290 : b < 51401290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0129 b hb (by omega) (by omega)
          else
            if h_51401300 : b < 51401300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0131 b hb (by omega) (by omega)
      else
        if h_51401340 : b < 51401340 then
          if h_51401320 : b < 51401320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0132 b hb (by omega) (by omega)
          else
            if h_51401330 : b < 51401330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0134 b hb (by omega) (by omega)
        else
          if h_51401350 : b < 51401350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0135 b hb (by omega) (by omega)
          else
            if h_51401360 : b < 51401360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0137 b hb (by omega) (by omega)
    else
      if h_51401430 : b < 51401430 then
        if h_51401400 : b < 51401400 then
          if h_51401380 : b < 51401380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0138 b hb (by omega) (by omega)
          else
            if h_51401390 : b < 51401390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0140 b hb (by omega) (by omega)
        else
          if h_51401410 : b < 51401410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0141 b hb (by omega) (by omega)
          else
            if h_51401420 : b < 51401420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0143 b hb (by omega) (by omega)
      else
        if h_51401460 : b < 51401460 then
          if h_51401440 : b < 51401440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0144 b hb (by omega) (by omega)
          else
            if h_51401450 : b < 51401450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0146 b hb (by omega) (by omega)
        else
          if h_51401480 : b < 51401480 then
            if h_51401470 : b < 51401470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0148 b hb (by omega) (by omega)
          else
            if h_51401490 : b < 51401490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0150 b hb (by omega) (by omega)
