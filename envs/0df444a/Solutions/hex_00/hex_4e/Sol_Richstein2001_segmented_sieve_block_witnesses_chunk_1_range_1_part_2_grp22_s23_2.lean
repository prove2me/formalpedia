-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:06:10.030542+00:00
-- url     : https://prove2.me/submissions/af922c73-3906-472c-a9d9-c93ac982f692

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_40.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1101
import Theorems.hex_b9.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1102
import Theorems.hex_10.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1103
import Theorems.hex_c4.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1104
import Theorems.hex_1a.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1105
import Theorems.hex_da.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1106
import Theorems.hex_ed.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1107
import Theorems.hex_1c.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1108
import Theorems.hex_a3.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1109
import Theorems.hex_ce.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1110
import Theorems.hex_a0.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1111
import Theorems.hex_ae.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1112
import Theorems.hex_9e.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1113
import Theorems.hex_80.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1114
import Theorems.hex_9c.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1115
import Theorems.hex_0d.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1116
import Theorems.hex_d9.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1117
import Theorems.hex_46.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1118
import Theorems.hex_ba.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1119
import Theorems.hex_60.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1120
import Theorems.hex_97.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1121
import Theorems.hex_86.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1122
import Theorems.hex_7b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1123
import Theorems.hex_69.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1124
import Theorems.hex_94.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1125
import Theorems.hex_41.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1126
import Theorems.hex_b0.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1127
import Theorems.hex_10.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1128
import Theorems.hex_5e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1129
import Theorems.hex_ac.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1130
import Theorems.hex_4a.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1131
import Theorems.hex_cc.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1132
import Theorems.hex_95.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1133
import Theorems.hex_db.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1134
import Theorems.hex_4b.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1135
import Theorems.hex_5a.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1136
import Theorems.hex_e6.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1137
import Theorems.hex_c5.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1138
import Theorems.hex_d4.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1139
import Theorems.hex_bf.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1140
import Theorems.hex_81.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1141
import Theorems.hex_4b.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1142
import Theorems.hex_5a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1143
import Theorems.hex_45.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1144
import Theorems.hex_1b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1145
import Theorems.hex_aa.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1146
import Theorems.hex_6f.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1147
import Theorems.hex_98.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1148
import Theorems.hex_97.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1149
import Theorems.hex_24.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51851000 <= b) (hhi : b < 51851500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51851250 : b < 51851250 then
    if h_51851120 : b < 51851120 then
      if h_51851060 : b < 51851060 then
        if h_51851030 : b < 51851030 then
          if h_51851010 : b < 51851010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1101 b hb (by omega) (by omega)
          else
            if h_51851020 : b < 51851020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1103 b hb (by omega) (by omega)
        else
          if h_51851040 : b < 51851040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1104 b hb (by omega) (by omega)
          else
            if h_51851050 : b < 51851050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1106 b hb (by omega) (by omega)
      else
        if h_51851090 : b < 51851090 then
          if h_51851070 : b < 51851070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1107 b hb (by omega) (by omega)
          else
            if h_51851080 : b < 51851080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1109 b hb (by omega) (by omega)
        else
          if h_51851100 : b < 51851100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1110 b hb (by omega) (by omega)
          else
            if h_51851110 : b < 51851110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1112 b hb (by omega) (by omega)
    else
      if h_51851180 : b < 51851180 then
        if h_51851150 : b < 51851150 then
          if h_51851130 : b < 51851130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1113 b hb (by omega) (by omega)
          else
            if h_51851140 : b < 51851140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1115 b hb (by omega) (by omega)
        else
          if h_51851160 : b < 51851160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1116 b hb (by omega) (by omega)
          else
            if h_51851170 : b < 51851170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1118 b hb (by omega) (by omega)
      else
        if h_51851210 : b < 51851210 then
          if h_51851190 : b < 51851190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1119 b hb (by omega) (by omega)
          else
            if h_51851200 : b < 51851200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1121 b hb (by omega) (by omega)
        else
          if h_51851230 : b < 51851230 then
            if h_51851220 : b < 51851220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1123 b hb (by omega) (by omega)
          else
            if h_51851240 : b < 51851240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1125 b hb (by omega) (by omega)
  else
    if h_51851370 : b < 51851370 then
      if h_51851310 : b < 51851310 then
        if h_51851280 : b < 51851280 then
          if h_51851260 : b < 51851260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1126 b hb (by omega) (by omega)
          else
            if h_51851270 : b < 51851270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1128 b hb (by omega) (by omega)
        else
          if h_51851290 : b < 51851290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1129 b hb (by omega) (by omega)
          else
            if h_51851300 : b < 51851300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1131 b hb (by omega) (by omega)
      else
        if h_51851340 : b < 51851340 then
          if h_51851320 : b < 51851320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1132 b hb (by omega) (by omega)
          else
            if h_51851330 : b < 51851330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1134 b hb (by omega) (by omega)
        else
          if h_51851350 : b < 51851350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1135 b hb (by omega) (by omega)
          else
            if h_51851360 : b < 51851360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1137 b hb (by omega) (by omega)
    else
      if h_51851430 : b < 51851430 then
        if h_51851400 : b < 51851400 then
          if h_51851380 : b < 51851380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1138 b hb (by omega) (by omega)
          else
            if h_51851390 : b < 51851390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1140 b hb (by omega) (by omega)
        else
          if h_51851410 : b < 51851410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1141 b hb (by omega) (by omega)
          else
            if h_51851420 : b < 51851420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1143 b hb (by omega) (by omega)
      else
        if h_51851460 : b < 51851460 then
          if h_51851440 : b < 51851440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1144 b hb (by omega) (by omega)
          else
            if h_51851450 : b < 51851450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1146 b hb (by omega) (by omega)
        else
          if h_51851480 : b < 51851480 then
            if h_51851470 : b < 51851470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1148 b hb (by omega) (by omega)
          else
            if h_51851490 : b < 51851490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1150 b hb (by omega) (by omega)
