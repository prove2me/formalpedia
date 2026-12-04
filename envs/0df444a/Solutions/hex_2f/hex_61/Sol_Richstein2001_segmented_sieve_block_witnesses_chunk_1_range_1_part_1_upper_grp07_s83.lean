-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s83
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-03T11:43:02.690187+00:00
-- url     : https://prove2.me/submissions/d15c2c29-fd88-4036-8fb3-8c7c2a9f0454

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3a.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4101
import Theorems.hex_2f.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4102
import Theorems.hex_a5.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4103
import Theorems.hex_5f.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4104
import Theorems.hex_85.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4105
import Theorems.hex_84.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4106
import Theorems.hex_81.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4107
import Theorems.hex_1d.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4108
import Theorems.hex_ef.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4109
import Theorems.hex_21.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4110
import Theorems.hex_c2.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4111
import Theorems.hex_58.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4112
import Theorems.hex_7c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4113
import Theorems.hex_06.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4114
import Theorems.hex_9d.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4115
import Theorems.hex_b7.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4116
import Theorems.hex_2c.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4117
import Theorems.hex_34.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4118
import Theorems.hex_06.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4119
import Theorems.hex_88.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4120
import Theorems.hex_c2.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4121
import Theorems.hex_f2.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4122
import Theorems.hex_ec.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4123
import Theorems.hex_e8.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4124
import Theorems.hex_d0.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4125
import Theorems.hex_a8.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4126
import Theorems.hex_7d.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4127
import Theorems.hex_c5.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4128
import Theorems.hex_f0.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4129
import Theorems.hex_fd.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4130
import Theorems.hex_4e.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4131
import Theorems.hex_48.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4132
import Theorems.hex_3d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4133
import Theorems.hex_4b.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4134
import Theorems.hex_20.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4135
import Theorems.hex_d0.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4136
import Theorems.hex_d5.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4137
import Theorems.hex_bb.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4138
import Theorems.hex_95.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4139
import Theorems.hex_88.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4140
import Theorems.hex_8f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4141
import Theorems.hex_13.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4142
import Theorems.hex_db.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4143
import Theorems.hex_e8.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4144
import Theorems.hex_94.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4145
import Theorems.hex_af.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4146
import Theorems.hex_4f.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4147
import Theorems.hex_7c.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4148
import Theorems.hex_f7.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4149
import Theorems.hex_3a.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s83` (blocks [50348000, 50348500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50348000 <= b) (hhi : b < 50348500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50348250 with h24 | h24
  · rcases Nat.lt_or_ge b 50348130 with h12 | h12
    · rcases Nat.lt_or_ge b 50348070 with h6 | h6
      · rcases Nat.lt_or_ge b 50348040 with h3 | h3
        · rcases Nat.lt_or_ge b 50348020 with h1 | h1
          · rcases Nat.lt_or_ge b 50348010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4101 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4102 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50348030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4103 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4104 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348060 with h5 | h5
          · rcases Nat.lt_or_ge b 50348050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4105 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4106 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4107 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50348100 with h9 | h9
        · rcases Nat.lt_or_ge b 50348090 with h8 | h8
          · rcases Nat.lt_or_ge b 50348080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4108 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4109 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4110 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348120 with h11 | h11
          · rcases Nat.lt_or_ge b 50348110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4111 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4112 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4113 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50348190 with h18 | h18
      · rcases Nat.lt_or_ge b 50348160 with h15 | h15
        · rcases Nat.lt_or_ge b 50348150 with h14 | h14
          · rcases Nat.lt_or_ge b 50348140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4114 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4115 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4116 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348180 with h17 | h17
          · rcases Nat.lt_or_ge b 50348170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4117 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4118 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4119 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50348220 with h21 | h21
        · rcases Nat.lt_or_ge b 50348210 with h20 | h20
          · rcases Nat.lt_or_ge b 50348200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4120 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4121 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4122 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348240 with h23 | h23
          · rcases Nat.lt_or_ge b 50348230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4123 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4124 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4125 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50348380 with h37 | h37
    · rcases Nat.lt_or_ge b 50348320 with h31 | h31
      · rcases Nat.lt_or_ge b 50348290 with h28 | h28
        · rcases Nat.lt_or_ge b 50348270 with h26 | h26
          · rcases Nat.lt_or_ge b 50348260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4126 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4127 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50348280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4128 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4129 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348310 with h30 | h30
          · rcases Nat.lt_or_ge b 50348300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4130 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4131 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4132 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50348350 with h34 | h34
        · rcases Nat.lt_or_ge b 50348340 with h33 | h33
          · rcases Nat.lt_or_ge b 50348330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4133 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4134 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4135 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348370 with h36 | h36
          · rcases Nat.lt_or_ge b 50348360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4136 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4137 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4138 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50348440 with h43 | h43
      · rcases Nat.lt_or_ge b 50348410 with h40 | h40
        · rcases Nat.lt_or_ge b 50348400 with h39 | h39
          · rcases Nat.lt_or_ge b 50348390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4139 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4140 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4141 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348430 with h42 | h42
          · rcases Nat.lt_or_ge b 50348420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4142 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4143 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4144 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50348470 with h46 | h46
        · rcases Nat.lt_or_ge b 50348460 with h45 | h45
          · rcases Nat.lt_or_ge b 50348450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4145 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4146 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4147 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50348490 with h48 | h48
          · rcases Nat.lt_or_ge b 50348480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4148 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4149 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4150 b hb (by omega) (by omega)
