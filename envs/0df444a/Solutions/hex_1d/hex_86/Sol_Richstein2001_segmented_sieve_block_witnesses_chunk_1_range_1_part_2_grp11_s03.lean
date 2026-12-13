-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s03
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T02:50:29.334976+00:00
-- url     : https://prove2.me/submissions/6e8dc504-3866-4ccd-88bc-544e0264b999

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

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s03` (blocks [51401000, 51401500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51401000 <= b) (hhi : b < 51401500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51401250 with h24 | h24
  · rcases Nat.lt_or_ge b 51401130 with h12 | h12
    · rcases Nat.lt_or_ge b 51401070 with h6 | h6
      · rcases Nat.lt_or_ge b 51401040 with h3 | h3
        · rcases Nat.lt_or_ge b 51401020 with h1 | h1
          · rcases Nat.lt_or_ge b 51401010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0101 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0102 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51401030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0103 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0104 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401060 with h5 | h5
          · rcases Nat.lt_or_ge b 51401050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0105 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0106 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0107 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51401100 with h9 | h9
        · rcases Nat.lt_or_ge b 51401090 with h8 | h8
          · rcases Nat.lt_or_ge b 51401080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0108 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0109 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0110 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401120 with h11 | h11
          · rcases Nat.lt_or_ge b 51401110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0111 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0112 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0113 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51401190 with h18 | h18
      · rcases Nat.lt_or_ge b 51401160 with h15 | h15
        · rcases Nat.lt_or_ge b 51401150 with h14 | h14
          · rcases Nat.lt_or_ge b 51401140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0114 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0115 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0116 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401180 with h17 | h17
          · rcases Nat.lt_or_ge b 51401170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0117 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0118 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0119 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51401220 with h21 | h21
        · rcases Nat.lt_or_ge b 51401210 with h20 | h20
          · rcases Nat.lt_or_ge b 51401200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0120 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0121 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0122 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401240 with h23 | h23
          · rcases Nat.lt_or_ge b 51401230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0123 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0124 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0125 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51401380 with h37 | h37
    · rcases Nat.lt_or_ge b 51401320 with h31 | h31
      · rcases Nat.lt_or_ge b 51401290 with h28 | h28
        · rcases Nat.lt_or_ge b 51401270 with h26 | h26
          · rcases Nat.lt_or_ge b 51401260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0126 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0127 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51401280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0128 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0129 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401310 with h30 | h30
          · rcases Nat.lt_or_ge b 51401300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0130 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0131 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0132 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51401350 with h34 | h34
        · rcases Nat.lt_or_ge b 51401340 with h33 | h33
          · rcases Nat.lt_or_ge b 51401330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0133 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0134 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0135 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401370 with h36 | h36
          · rcases Nat.lt_or_ge b 51401360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0136 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0137 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0138 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51401440 with h43 | h43
      · rcases Nat.lt_or_ge b 51401410 with h40 | h40
        · rcases Nat.lt_or_ge b 51401400 with h39 | h39
          · rcases Nat.lt_or_ge b 51401390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0139 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0140 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0141 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401430 with h42 | h42
          · rcases Nat.lt_or_ge b 51401420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0142 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0143 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0144 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51401470 with h46 | h46
        · rcases Nat.lt_or_ge b 51401460 with h45 | h45
          · rcases Nat.lt_or_ge b 51401450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0145 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0146 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0147 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51401490 with h48 | h48
          · rcases Nat.lt_or_ge b 51401480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0148 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0149 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0150 b hb (by omega) (by omega)
