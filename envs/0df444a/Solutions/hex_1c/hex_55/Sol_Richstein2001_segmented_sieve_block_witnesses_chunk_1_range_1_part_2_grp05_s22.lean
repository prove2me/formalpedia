-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T04:09:05.810071+00:00
-- url     : https://prove2.me/submissions/21ea17f6-d210-460b-a3ed-2d9149e0d881

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_12.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1051
import Theorems.hex_b0.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1052
import Theorems.hex_5a.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1053
import Theorems.hex_ad.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1054
import Theorems.hex_fa.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1055
import Theorems.hex_1b.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1056
import Theorems.hex_3a.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1057
import Theorems.hex_3a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1058
import Theorems.hex_5a.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1059
import Theorems.hex_0a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1060
import Theorems.hex_58.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1061
import Theorems.hex_46.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1062
import Theorems.hex_bf.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1063
import Theorems.hex_f4.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1064
import Theorems.hex_a8.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1065
import Theorems.hex_b0.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1066
import Theorems.hex_bc.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1067
import Theorems.hex_8f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1068
import Theorems.hex_62.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1069
import Theorems.hex_3d.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1070
import Theorems.hex_e8.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1071
import Theorems.hex_e7.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1072
import Theorems.hex_9c.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1073
import Theorems.hex_54.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1074
import Theorems.hex_1e.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1075
import Theorems.hex_b6.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1076
import Theorems.hex_bb.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1077
import Theorems.hex_d1.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1078
import Theorems.hex_99.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1079
import Theorems.hex_32.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1080
import Theorems.hex_ab.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1081
import Theorems.hex_01.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1082
import Theorems.hex_cb.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1083
import Theorems.hex_4d.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1084
import Theorems.hex_0f.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1085
import Theorems.hex_ac.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1086
import Theorems.hex_7b.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1087
import Theorems.hex_91.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1088
import Theorems.hex_e0.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1089
import Theorems.hex_d2.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1090
import Theorems.hex_61.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1091
import Theorems.hex_6d.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1092
import Theorems.hex_9e.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1093
import Theorems.hex_ef.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1094
import Theorems.hex_b4.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1095
import Theorems.hex_34.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1096
import Theorems.hex_88.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1097
import Theorems.hex_fb.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1098
import Theorems.hex_d8.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1099
import Theorems.hex_41.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s22` (blocks [51170500, 51171000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51170500 <= b) (hhi : b < 51171000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51170750 with h24 | h24
  · rcases Nat.lt_or_ge b 51170630 with h12 | h12
    · rcases Nat.lt_or_ge b 51170570 with h6 | h6
      · rcases Nat.lt_or_ge b 51170540 with h3 | h3
        · rcases Nat.lt_or_ge b 51170520 with h1 | h1
          · rcases Nat.lt_or_ge b 51170510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51170530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170560 with h5 | h5
          · rcases Nat.lt_or_ge b 51170550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51170600 with h9 | h9
        · rcases Nat.lt_or_ge b 51170590 with h8 | h8
          · rcases Nat.lt_or_ge b 51170580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170620 with h11 | h11
          · rcases Nat.lt_or_ge b 51170610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51170690 with h18 | h18
      · rcases Nat.lt_or_ge b 51170660 with h15 | h15
        · rcases Nat.lt_or_ge b 51170650 with h14 | h14
          · rcases Nat.lt_or_ge b 51170640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170680 with h17 | h17
          · rcases Nat.lt_or_ge b 51170670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51170720 with h21 | h21
        · rcases Nat.lt_or_ge b 51170710 with h20 | h20
          · rcases Nat.lt_or_ge b 51170700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170740 with h23 | h23
          · rcases Nat.lt_or_ge b 51170730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51170880 with h37 | h37
    · rcases Nat.lt_or_ge b 51170820 with h31 | h31
      · rcases Nat.lt_or_ge b 51170790 with h28 | h28
        · rcases Nat.lt_or_ge b 51170770 with h26 | h26
          · rcases Nat.lt_or_ge b 51170760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51170780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170810 with h30 | h30
          · rcases Nat.lt_or_ge b 51170800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51170850 with h34 | h34
        · rcases Nat.lt_or_ge b 51170840 with h33 | h33
          · rcases Nat.lt_or_ge b 51170830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170870 with h36 | h36
          · rcases Nat.lt_or_ge b 51170860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51170940 with h43 | h43
      · rcases Nat.lt_or_ge b 51170910 with h40 | h40
        · rcases Nat.lt_or_ge b 51170900 with h39 | h39
          · rcases Nat.lt_or_ge b 51170890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170930 with h42 | h42
          · rcases Nat.lt_or_ge b 51170920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51170970 with h46 | h46
        · rcases Nat.lt_or_ge b 51170960 with h45 | h45
          · rcases Nat.lt_or_ge b 51170950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51170990 with h48 | h48
          · rcases Nat.lt_or_ge b 51170980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k1100 b hb (by omega) (by omega)
