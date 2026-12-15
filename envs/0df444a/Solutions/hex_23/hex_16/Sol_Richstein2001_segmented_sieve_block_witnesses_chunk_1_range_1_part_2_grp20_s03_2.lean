-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:58:34.090217+00:00
-- url     : https://prove2.me/submissions/8bac254c-7a27-43cb-a573-32008d063117

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_76.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0101
import Theorems.hex_e2.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0102
import Theorems.hex_ab.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0103
import Theorems.hex_55.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0104
import Theorems.hex_1c.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0105
import Theorems.hex_04.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0106
import Theorems.hex_db.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0107
import Theorems.hex_9a.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0108
import Theorems.hex_83.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0109
import Theorems.hex_76.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0110
import Theorems.hex_d3.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0111
import Theorems.hex_af.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0112
import Theorems.hex_04.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0113
import Theorems.hex_84.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0114
import Theorems.hex_7b.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0115
import Theorems.hex_f9.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0116
import Theorems.hex_83.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0117
import Theorems.hex_2c.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0118
import Theorems.hex_ae.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0119
import Theorems.hex_02.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0120
import Theorems.hex_09.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0121
import Theorems.hex_b1.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0122
import Theorems.hex_a1.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0123
import Theorems.hex_e2.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0124
import Theorems.hex_0b.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0125
import Theorems.hex_e9.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0126
import Theorems.hex_ad.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0127
import Theorems.hex_40.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0128
import Theorems.hex_59.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0129
import Theorems.hex_cc.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0130
import Theorems.hex_72.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0131
import Theorems.hex_05.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0132
import Theorems.hex_a8.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0133
import Theorems.hex_56.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0134
import Theorems.hex_1a.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0135
import Theorems.hex_15.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0136
import Theorems.hex_a3.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0137
import Theorems.hex_ef.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0138
import Theorems.hex_e9.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0139
import Theorems.hex_b6.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0140
import Theorems.hex_7a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0141
import Theorems.hex_2e.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0142
import Theorems.hex_fa.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0143
import Theorems.hex_34.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0144
import Theorems.hex_40.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0145
import Theorems.hex_e0.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0146
import Theorems.hex_ac.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0147
import Theorems.hex_df.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0148
import Theorems.hex_21.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0149
import Theorems.hex_a9.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51761000 <= b) (hhi : b < 51761500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51761250 : b < 51761250 then
    if h_51761120 : b < 51761120 then
      if h_51761060 : b < 51761060 then
        if h_51761030 : b < 51761030 then
          if h_51761010 : b < 51761010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0101 b hb (by omega) (by omega)
          else
            if h_51761020 : b < 51761020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0103 b hb (by omega) (by omega)
        else
          if h_51761040 : b < 51761040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0104 b hb (by omega) (by omega)
          else
            if h_51761050 : b < 51761050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0106 b hb (by omega) (by omega)
      else
        if h_51761090 : b < 51761090 then
          if h_51761070 : b < 51761070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0107 b hb (by omega) (by omega)
          else
            if h_51761080 : b < 51761080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0109 b hb (by omega) (by omega)
        else
          if h_51761100 : b < 51761100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0110 b hb (by omega) (by omega)
          else
            if h_51761110 : b < 51761110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0112 b hb (by omega) (by omega)
    else
      if h_51761180 : b < 51761180 then
        if h_51761150 : b < 51761150 then
          if h_51761130 : b < 51761130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0113 b hb (by omega) (by omega)
          else
            if h_51761140 : b < 51761140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0115 b hb (by omega) (by omega)
        else
          if h_51761160 : b < 51761160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0116 b hb (by omega) (by omega)
          else
            if h_51761170 : b < 51761170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0118 b hb (by omega) (by omega)
      else
        if h_51761210 : b < 51761210 then
          if h_51761190 : b < 51761190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0119 b hb (by omega) (by omega)
          else
            if h_51761200 : b < 51761200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0121 b hb (by omega) (by omega)
        else
          if h_51761230 : b < 51761230 then
            if h_51761220 : b < 51761220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0123 b hb (by omega) (by omega)
          else
            if h_51761240 : b < 51761240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0125 b hb (by omega) (by omega)
  else
    if h_51761370 : b < 51761370 then
      if h_51761310 : b < 51761310 then
        if h_51761280 : b < 51761280 then
          if h_51761260 : b < 51761260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0126 b hb (by omega) (by omega)
          else
            if h_51761270 : b < 51761270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0128 b hb (by omega) (by omega)
        else
          if h_51761290 : b < 51761290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0129 b hb (by omega) (by omega)
          else
            if h_51761300 : b < 51761300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0131 b hb (by omega) (by omega)
      else
        if h_51761340 : b < 51761340 then
          if h_51761320 : b < 51761320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0132 b hb (by omega) (by omega)
          else
            if h_51761330 : b < 51761330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0134 b hb (by omega) (by omega)
        else
          if h_51761350 : b < 51761350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0135 b hb (by omega) (by omega)
          else
            if h_51761360 : b < 51761360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0137 b hb (by omega) (by omega)
    else
      if h_51761430 : b < 51761430 then
        if h_51761400 : b < 51761400 then
          if h_51761380 : b < 51761380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0138 b hb (by omega) (by omega)
          else
            if h_51761390 : b < 51761390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0140 b hb (by omega) (by omega)
        else
          if h_51761410 : b < 51761410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0141 b hb (by omega) (by omega)
          else
            if h_51761420 : b < 51761420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0143 b hb (by omega) (by omega)
      else
        if h_51761460 : b < 51761460 then
          if h_51761440 : b < 51761440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0144 b hb (by omega) (by omega)
          else
            if h_51761450 : b < 51761450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0146 b hb (by omega) (by omega)
        else
          if h_51761480 : b < 51761480 then
            if h_51761470 : b < 51761470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0148 b hb (by omega) (by omega)
          else
            if h_51761490 : b < 51761490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0150 b hb (by omega) (by omega)
