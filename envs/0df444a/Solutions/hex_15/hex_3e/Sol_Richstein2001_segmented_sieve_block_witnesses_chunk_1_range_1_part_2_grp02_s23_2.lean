-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:53:25.890759+00:00
-- url     : https://prove2.me/submissions/236895c0-936a-4c8b-81d2-13921ead17b2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_14.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1101
import Theorems.hex_85.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1102
import Theorems.hex_8a.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1103
import Theorems.hex_b4.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1104
import Theorems.hex_da.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1105
import Theorems.hex_9d.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1106
import Theorems.hex_bf.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1107
import Theorems.hex_5f.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1108
import Theorems.hex_63.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1109
import Theorems.hex_97.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1110
import Theorems.hex_1e.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1111
import Theorems.hex_4f.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1112
import Theorems.hex_bf.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1113
import Theorems.hex_42.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1114
import Theorems.hex_fa.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1115
import Theorems.hex_06.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1116
import Theorems.hex_9f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1117
import Theorems.hex_12.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1118
import Theorems.hex_90.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1119
import Theorems.hex_8d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1120
import Theorems.hex_d5.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1121
import Theorems.hex_62.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1122
import Theorems.hex_9c.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1123
import Theorems.hex_43.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1124
import Theorems.hex_bd.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1125
import Theorems.hex_9e.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1126
import Theorems.hex_38.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1127
import Theorems.hex_42.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1128
import Theorems.hex_42.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1129
import Theorems.hex_94.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1130
import Theorems.hex_12.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1131
import Theorems.hex_3b.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1132
import Theorems.hex_c5.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1133
import Theorems.hex_dd.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1134
import Theorems.hex_9c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1135
import Theorems.hex_1f.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1136
import Theorems.hex_97.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1137
import Theorems.hex_da.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1138
import Theorems.hex_54.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1139
import Theorems.hex_db.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1140
import Theorems.hex_a5.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1141
import Theorems.hex_c4.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1142
import Theorems.hex_e7.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1143
import Theorems.hex_67.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1144
import Theorems.hex_18.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1145
import Theorems.hex_24.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1146
import Theorems.hex_d1.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1147
import Theorems.hex_73.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1148
import Theorems.hex_9a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1149
import Theorems.hex_c3.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51051000 <= b) (hhi : b < 51051500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51051250 : b < 51051250 then
    if h_51051120 : b < 51051120 then
      if h_51051060 : b < 51051060 then
        if h_51051030 : b < 51051030 then
          if h_51051010 : b < 51051010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1101 b hb (by omega) (by omega)
          else
            if h_51051020 : b < 51051020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1103 b hb (by omega) (by omega)
        else
          if h_51051040 : b < 51051040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1104 b hb (by omega) (by omega)
          else
            if h_51051050 : b < 51051050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1106 b hb (by omega) (by omega)
      else
        if h_51051090 : b < 51051090 then
          if h_51051070 : b < 51051070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1107 b hb (by omega) (by omega)
          else
            if h_51051080 : b < 51051080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1109 b hb (by omega) (by omega)
        else
          if h_51051100 : b < 51051100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1110 b hb (by omega) (by omega)
          else
            if h_51051110 : b < 51051110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1112 b hb (by omega) (by omega)
    else
      if h_51051180 : b < 51051180 then
        if h_51051150 : b < 51051150 then
          if h_51051130 : b < 51051130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1113 b hb (by omega) (by omega)
          else
            if h_51051140 : b < 51051140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1115 b hb (by omega) (by omega)
        else
          if h_51051160 : b < 51051160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1116 b hb (by omega) (by omega)
          else
            if h_51051170 : b < 51051170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1118 b hb (by omega) (by omega)
      else
        if h_51051210 : b < 51051210 then
          if h_51051190 : b < 51051190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1119 b hb (by omega) (by omega)
          else
            if h_51051200 : b < 51051200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1121 b hb (by omega) (by omega)
        else
          if h_51051230 : b < 51051230 then
            if h_51051220 : b < 51051220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1123 b hb (by omega) (by omega)
          else
            if h_51051240 : b < 51051240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1125 b hb (by omega) (by omega)
  else
    if h_51051370 : b < 51051370 then
      if h_51051310 : b < 51051310 then
        if h_51051280 : b < 51051280 then
          if h_51051260 : b < 51051260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1126 b hb (by omega) (by omega)
          else
            if h_51051270 : b < 51051270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1128 b hb (by omega) (by omega)
        else
          if h_51051290 : b < 51051290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1129 b hb (by omega) (by omega)
          else
            if h_51051300 : b < 51051300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1131 b hb (by omega) (by omega)
      else
        if h_51051340 : b < 51051340 then
          if h_51051320 : b < 51051320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1132 b hb (by omega) (by omega)
          else
            if h_51051330 : b < 51051330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1134 b hb (by omega) (by omega)
        else
          if h_51051350 : b < 51051350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1135 b hb (by omega) (by omega)
          else
            if h_51051360 : b < 51051360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1137 b hb (by omega) (by omega)
    else
      if h_51051430 : b < 51051430 then
        if h_51051400 : b < 51051400 then
          if h_51051380 : b < 51051380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1138 b hb (by omega) (by omega)
          else
            if h_51051390 : b < 51051390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1140 b hb (by omega) (by omega)
        else
          if h_51051410 : b < 51051410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1141 b hb (by omega) (by omega)
          else
            if h_51051420 : b < 51051420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1143 b hb (by omega) (by omega)
      else
        if h_51051460 : b < 51051460 then
          if h_51051440 : b < 51051440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1144 b hb (by omega) (by omega)
          else
            if h_51051450 : b < 51051450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1146 b hb (by omega) (by omega)
        else
          if h_51051480 : b < 51051480 then
            if h_51051470 : b < 51051470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1148 b hb (by omega) (by omega)
          else
            if h_51051490 : b < 51051490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1150 b hb (by omega) (by omega)
