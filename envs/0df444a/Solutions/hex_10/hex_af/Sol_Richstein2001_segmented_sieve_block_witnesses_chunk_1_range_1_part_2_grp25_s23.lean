-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s23
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T16:21:08.605806+00:00
-- url     : https://prove2.me/submissions/e9c22d4d-d598-4cb8-9b48-04692e0a8192

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f7.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1101
import Theorems.hex_b1.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1102
import Theorems.hex_73.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1103
import Theorems.hex_f8.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1104
import Theorems.hex_4e.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1105
import Theorems.hex_00.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1106
import Theorems.hex_7a.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1107
import Theorems.hex_14.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1108
import Theorems.hex_23.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1109
import Theorems.hex_50.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1110
import Theorems.hex_57.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1111
import Theorems.hex_c8.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1112
import Theorems.hex_e6.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1113
import Theorems.hex_23.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1114
import Theorems.hex_ad.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1115
import Theorems.hex_68.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1116
import Theorems.hex_02.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1117
import Theorems.hex_a6.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1118
import Theorems.hex_6e.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1119
import Theorems.hex_e3.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1120
import Theorems.hex_94.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1121
import Theorems.hex_2a.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1122
import Theorems.hex_7d.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1123
import Theorems.hex_f5.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1124
import Theorems.hex_90.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1125
import Theorems.hex_e0.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1126
import Theorems.hex_f0.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1127
import Theorems.hex_7d.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1128
import Theorems.hex_87.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1129
import Theorems.hex_5a.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1130
import Theorems.hex_f2.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1131
import Theorems.hex_92.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1132
import Theorems.hex_91.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1133
import Theorems.hex_6a.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1134
import Theorems.hex_d2.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1135
import Theorems.hex_36.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1136
import Theorems.hex_38.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1137
import Theorems.hex_a4.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1138
import Theorems.hex_5c.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1139
import Theorems.hex_a7.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1140
import Theorems.hex_1c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1141
import Theorems.hex_43.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1142
import Theorems.hex_6e.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1143
import Theorems.hex_11.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1144
import Theorems.hex_de.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1145
import Theorems.hex_e1.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1146
import Theorems.hex_38.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1147
import Theorems.hex_c6.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1148
import Theorems.hex_a3.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1149
import Theorems.hex_86.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s23` (blocks [51971000, 51971500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51971000 <= b) (hhi : b < 51971500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51971250 with h24 | h24
  · rcases Nat.lt_or_ge b 51971130 with h12 | h12
    · rcases Nat.lt_or_ge b 51971070 with h6 | h6
      · rcases Nat.lt_or_ge b 51971040 with h3 | h3
        · rcases Nat.lt_or_ge b 51971020 with h1 | h1
          · rcases Nat.lt_or_ge b 51971010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1101 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1102 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51971030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1103 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1104 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971060 with h5 | h5
          · rcases Nat.lt_or_ge b 51971050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1105 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1106 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1107 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51971100 with h9 | h9
        · rcases Nat.lt_or_ge b 51971090 with h8 | h8
          · rcases Nat.lt_or_ge b 51971080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1108 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1109 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1110 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971120 with h11 | h11
          · rcases Nat.lt_or_ge b 51971110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1111 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1112 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1113 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51971190 with h18 | h18
      · rcases Nat.lt_or_ge b 51971160 with h15 | h15
        · rcases Nat.lt_or_ge b 51971150 with h14 | h14
          · rcases Nat.lt_or_ge b 51971140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1114 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1115 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1116 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971180 with h17 | h17
          · rcases Nat.lt_or_ge b 51971170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1117 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1118 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1119 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51971220 with h21 | h21
        · rcases Nat.lt_or_ge b 51971210 with h20 | h20
          · rcases Nat.lt_or_ge b 51971200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1120 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1121 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1122 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971240 with h23 | h23
          · rcases Nat.lt_or_ge b 51971230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1123 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1124 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1125 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51971380 with h37 | h37
    · rcases Nat.lt_or_ge b 51971320 with h31 | h31
      · rcases Nat.lt_or_ge b 51971290 with h28 | h28
        · rcases Nat.lt_or_ge b 51971270 with h26 | h26
          · rcases Nat.lt_or_ge b 51971260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1126 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1127 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51971280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1128 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1129 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971310 with h30 | h30
          · rcases Nat.lt_or_ge b 51971300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1130 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1131 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1132 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51971350 with h34 | h34
        · rcases Nat.lt_or_ge b 51971340 with h33 | h33
          · rcases Nat.lt_or_ge b 51971330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1133 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1134 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1135 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971370 with h36 | h36
          · rcases Nat.lt_or_ge b 51971360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1136 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1137 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1138 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51971440 with h43 | h43
      · rcases Nat.lt_or_ge b 51971410 with h40 | h40
        · rcases Nat.lt_or_ge b 51971400 with h39 | h39
          · rcases Nat.lt_or_ge b 51971390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1139 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1140 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1141 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971430 with h42 | h42
          · rcases Nat.lt_or_ge b 51971420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1142 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1143 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1144 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51971470 with h46 | h46
        · rcases Nat.lt_or_ge b 51971460 with h45 | h45
          · rcases Nat.lt_or_ge b 51971450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1145 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1146 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1147 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51971490 with h48 | h48
          · rcases Nat.lt_or_ge b 51971480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1148 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1149 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1150 b hb (by omega) (by omega)
