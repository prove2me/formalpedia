-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s07
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T22:07:12.457038+00:00
-- url     : https://prove2.me/submissions/d42a06f6-19ff-4d82-aed4-4cfad5dcea06

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_03.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0151
import Theorems.hex_a0.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0152
import Theorems.hex_77.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0153
import Theorems.hex_9c.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0154
import Theorems.hex_23.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0155
import Theorems.hex_92.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0156
import Theorems.hex_c9.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0157
import Theorems.hex_db.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0158
import Theorems.hex_cb.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0159
import Theorems.hex_bf.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0160
import Theorems.hex_c5.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0161
import Theorems.hex_fd.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0162
import Theorems.hex_d0.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0163
import Theorems.hex_a4.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0164
import Theorems.hex_b7.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0165
import Theorems.hex_2b.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0166
import Theorems.hex_60.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0167
import Theorems.hex_96.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0168
import Theorems.hex_e4.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0169
import Theorems.hex_01.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0170
import Theorems.hex_38.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0171
import Theorems.hex_87.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0172
import Theorems.hex_84.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0173
import Theorems.hex_26.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0174
import Theorems.hex_20.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0175

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s07` (blocks [52483000, 52483500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52483000 <= b) (hhi : b < 52483500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52483260 with h12 | h12
  · rcases Nat.lt_or_ge b 52483140 with h6 | h6
    · rcases Nat.lt_or_ge b 52483080 with h3 | h3
      · rcases Nat.lt_or_ge b 52483040 with h1 | h1
        · rcases Nat.lt_or_ge b 52483020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0151 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0152 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52483060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0153 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0154 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52483120 with h5 | h5
        · rcases Nat.lt_or_ge b 52483100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0155 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0156 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0157 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52483200 with h9 | h9
      · rcases Nat.lt_or_ge b 52483180 with h8 | h8
        · rcases Nat.lt_or_ge b 52483160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0158 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0159 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0160 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52483240 with h11 | h11
        · rcases Nat.lt_or_ge b 52483220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0161 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0162 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0163 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52483380 with h18 | h18
    · rcases Nat.lt_or_ge b 52483320 with h15 | h15
      · rcases Nat.lt_or_ge b 52483300 with h14 | h14
        · rcases Nat.lt_or_ge b 52483280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0164 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0165 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0166 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52483360 with h17 | h17
        · rcases Nat.lt_or_ge b 52483340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0167 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0168 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0169 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52483440 with h21 | h21
      · rcases Nat.lt_or_ge b 52483420 with h20 | h20
        · rcases Nat.lt_or_ge b 52483400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0170 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0171 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0172 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52483480 with h23 | h23
        · rcases Nat.lt_or_ge b 52483460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0173 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0174 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0175 b hb (by omega) (by omega)
