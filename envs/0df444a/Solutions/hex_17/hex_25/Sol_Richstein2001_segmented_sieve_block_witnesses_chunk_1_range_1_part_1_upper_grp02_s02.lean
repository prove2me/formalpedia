-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s02
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-28T15:40:19.996213+00:00
-- url     : https://prove2.me/submissions/d7db06dc-e567-4282-a712-97a0fdc22143

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_63.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0051
import Theorems.hex_09.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0052
import Theorems.hex_ba.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0053
import Theorems.hex_68.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0054
import Theorems.hex_11.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0055
import Theorems.hex_d7.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0056
import Theorems.hex_1e.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0057
import Theorems.hex_3d.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0058
import Theorems.hex_25.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0059
import Theorems.hex_26.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0060
import Theorems.hex_a7.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0061
import Theorems.hex_6e.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0062
import Theorems.hex_e9.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0063
import Theorems.hex_fa.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0064
import Theorems.hex_f2.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0065
import Theorems.hex_20.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0066
import Theorems.hex_78.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0067
import Theorems.hex_57.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0068
import Theorems.hex_65.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0069
import Theorems.hex_e9.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0070
import Theorems.hex_9f.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0071
import Theorems.hex_e1.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0072
import Theorems.hex_73.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0073
import Theorems.hex_e3.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0074
import Theorems.hex_ee.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0075
import Theorems.hex_6f.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0076
import Theorems.hex_83.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0077
import Theorems.hex_b8.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0078
import Theorems.hex_bf.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0079
import Theorems.hex_cd.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0080
import Theorems.hex_aa.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0081
import Theorems.hex_62.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0082
import Theorems.hex_46.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0083
import Theorems.hex_cb.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0084
import Theorems.hex_38.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0085
import Theorems.hex_b8.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0086
import Theorems.hex_8f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0087
import Theorems.hex_9b.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0088
import Theorems.hex_fc.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0089
import Theorems.hex_aa.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0090
import Theorems.hex_93.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0091
import Theorems.hex_bc.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0092
import Theorems.hex_1b.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0093
import Theorems.hex_f4.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0094
import Theorems.hex_f1.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0095
import Theorems.hex_89.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0096
import Theorems.hex_a1.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0097
import Theorems.hex_fe.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0098
import Theorems.hex_09.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0099
import Theorems.hex_aa.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s02` (blocks [50060000, 50060500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50060000 <= b) (hhi : b < 50060500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50060250 with h24 | h24
  · rcases Nat.lt_or_ge b 50060130 with h12 | h12
    · rcases Nat.lt_or_ge b 50060070 with h6 | h6
      · rcases Nat.lt_or_ge b 50060040 with h3 | h3
        · rcases Nat.lt_or_ge b 50060020 with h1 | h1
          · rcases Nat.lt_or_ge b 50060010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50060030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060060 with h5 | h5
          · rcases Nat.lt_or_ge b 50060050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50060100 with h9 | h9
        · rcases Nat.lt_or_ge b 50060090 with h8 | h8
          · rcases Nat.lt_or_ge b 50060080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060120 with h11 | h11
          · rcases Nat.lt_or_ge b 50060110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50060190 with h18 | h18
      · rcases Nat.lt_or_ge b 50060160 with h15 | h15
        · rcases Nat.lt_or_ge b 50060150 with h14 | h14
          · rcases Nat.lt_or_ge b 50060140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060180 with h17 | h17
          · rcases Nat.lt_or_ge b 50060170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50060220 with h21 | h21
        · rcases Nat.lt_or_ge b 50060210 with h20 | h20
          · rcases Nat.lt_or_ge b 50060200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060240 with h23 | h23
          · rcases Nat.lt_or_ge b 50060230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50060380 with h37 | h37
    · rcases Nat.lt_or_ge b 50060320 with h31 | h31
      · rcases Nat.lt_or_ge b 50060290 with h28 | h28
        · rcases Nat.lt_or_ge b 50060270 with h26 | h26
          · rcases Nat.lt_or_ge b 50060260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50060280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060310 with h30 | h30
          · rcases Nat.lt_or_ge b 50060300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50060350 with h34 | h34
        · rcases Nat.lt_or_ge b 50060340 with h33 | h33
          · rcases Nat.lt_or_ge b 50060330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060370 with h36 | h36
          · rcases Nat.lt_or_ge b 50060360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50060440 with h43 | h43
      · rcases Nat.lt_or_ge b 50060410 with h40 | h40
        · rcases Nat.lt_or_ge b 50060400 with h39 | h39
          · rcases Nat.lt_or_ge b 50060390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060430 with h42 | h42
          · rcases Nat.lt_or_ge b 50060420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50060470 with h46 | h46
        · rcases Nat.lt_or_ge b 50060460 with h45 | h45
          · rcases Nat.lt_or_ge b 50060450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50060490 with h48 | h48
          · rcases Nat.lt_or_ge b 50060480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0100 b hb (by omega) (by omega)
