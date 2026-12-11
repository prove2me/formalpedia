-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T22:29:02.686709+00:00
-- url     : https://prove2.me/submissions/d883c5c0-ada5-4bcb-897d-a7557465427f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0a.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1051
import Theorems.hex_c5.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1052
import Theorems.hex_10.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1053
import Theorems.hex_04.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1054
import Theorems.hex_54.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1055
import Theorems.hex_fd.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1056
import Theorems.hex_64.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1057
import Theorems.hex_df.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1058
import Theorems.hex_06.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1059
import Theorems.hex_7b.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1060
import Theorems.hex_d0.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1061
import Theorems.hex_5d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1062
import Theorems.hex_99.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1063
import Theorems.hex_34.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1064
import Theorems.hex_d5.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1065
import Theorems.hex_c9.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1066
import Theorems.hex_b3.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1067
import Theorems.hex_b6.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1068
import Theorems.hex_d5.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1069
import Theorems.hex_2f.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1070
import Theorems.hex_84.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1071
import Theorems.hex_4c.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1072
import Theorems.hex_f6.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1073
import Theorems.hex_24.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1074
import Theorems.hex_7c.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1075
import Theorems.hex_d5.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1076
import Theorems.hex_4d.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1077
import Theorems.hex_41.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1078
import Theorems.hex_72.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1079
import Theorems.hex_56.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1080
import Theorems.hex_be.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1081
import Theorems.hex_35.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1082
import Theorems.hex_2e.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1083
import Theorems.hex_b9.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1084
import Theorems.hex_59.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1085
import Theorems.hex_84.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1086
import Theorems.hex_a8.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1087
import Theorems.hex_a1.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1088
import Theorems.hex_88.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1089
import Theorems.hex_d1.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1090
import Theorems.hex_29.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1091
import Theorems.hex_f6.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1092
import Theorems.hex_c3.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1093
import Theorems.hex_37.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1094
import Theorems.hex_1d.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1095
import Theorems.hex_62.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1096
import Theorems.hex_83.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1097
import Theorems.hex_cb.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1098
import Theorems.hex_87.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1099
import Theorems.hex_0e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s22` (blocks [51250500, 51251000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51250500 <= b) (hhi : b < 51251000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51250750 with h24 | h24
  · rcases Nat.lt_or_ge b 51250630 with h12 | h12
    · rcases Nat.lt_or_ge b 51250570 with h6 | h6
      · rcases Nat.lt_or_ge b 51250540 with h3 | h3
        · rcases Nat.lt_or_ge b 51250520 with h1 | h1
          · rcases Nat.lt_or_ge b 51250510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51250530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250560 with h5 | h5
          · rcases Nat.lt_or_ge b 51250550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51250600 with h9 | h9
        · rcases Nat.lt_or_ge b 51250590 with h8 | h8
          · rcases Nat.lt_or_ge b 51250580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250620 with h11 | h11
          · rcases Nat.lt_or_ge b 51250610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51250690 with h18 | h18
      · rcases Nat.lt_or_ge b 51250660 with h15 | h15
        · rcases Nat.lt_or_ge b 51250650 with h14 | h14
          · rcases Nat.lt_or_ge b 51250640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250680 with h17 | h17
          · rcases Nat.lt_or_ge b 51250670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51250720 with h21 | h21
        · rcases Nat.lt_or_ge b 51250710 with h20 | h20
          · rcases Nat.lt_or_ge b 51250700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250740 with h23 | h23
          · rcases Nat.lt_or_ge b 51250730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51250880 with h37 | h37
    · rcases Nat.lt_or_ge b 51250820 with h31 | h31
      · rcases Nat.lt_or_ge b 51250790 with h28 | h28
        · rcases Nat.lt_or_ge b 51250770 with h26 | h26
          · rcases Nat.lt_or_ge b 51250760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51250780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250810 with h30 | h30
          · rcases Nat.lt_or_ge b 51250800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51250850 with h34 | h34
        · rcases Nat.lt_or_ge b 51250840 with h33 | h33
          · rcases Nat.lt_or_ge b 51250830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250870 with h36 | h36
          · rcases Nat.lt_or_ge b 51250860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51250940 with h43 | h43
      · rcases Nat.lt_or_ge b 51250910 with h40 | h40
        · rcases Nat.lt_or_ge b 51250900 with h39 | h39
          · rcases Nat.lt_or_ge b 51250890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250930 with h42 | h42
          · rcases Nat.lt_or_ge b 51250920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51250970 with h46 | h46
        · rcases Nat.lt_or_ge b 51250960 with h45 | h45
          · rcases Nat.lt_or_ge b 51250950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51250990 with h48 | h48
          · rcases Nat.lt_or_ge b 51250980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1100 b hb (by omega) (by omega)
