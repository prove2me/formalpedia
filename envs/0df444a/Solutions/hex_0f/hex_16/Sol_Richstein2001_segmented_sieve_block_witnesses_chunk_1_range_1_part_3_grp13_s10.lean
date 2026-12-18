-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s10
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T22:27:05.234752+00:00
-- url     : https://prove2.me/submissions/09a19f3d-f1c5-44df-a307-502fd758a59b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ac.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0226
import Theorems.hex_93.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0227
import Theorems.hex_38.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0228
import Theorems.hex_29.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0229
import Theorems.hex_c8.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0230
import Theorems.hex_93.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0231
import Theorems.hex_aa.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0232
import Theorems.hex_6a.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0233
import Theorems.hex_78.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0234
import Theorems.hex_89.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0235
import Theorems.hex_83.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0236
import Theorems.hex_5c.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0237
import Theorems.hex_61.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0238
import Theorems.hex_7d.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0239
import Theorems.hex_67.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0240
import Theorems.hex_d4.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0241
import Theorems.hex_87.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0242
import Theorems.hex_28.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0243
import Theorems.hex_96.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0244
import Theorems.hex_5d.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0245
import Theorems.hex_a8.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0246
import Theorems.hex_71.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0247
import Theorems.hex_73.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0248
import Theorems.hex_aa.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0249
import Theorems.hex_a4.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s10` (blocks [52484500, 52485000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52484500 <= b) (hhi : b < 52485000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52484760 with h12 | h12
  · rcases Nat.lt_or_ge b 52484640 with h6 | h6
    · rcases Nat.lt_or_ge b 52484580 with h3 | h3
      · rcases Nat.lt_or_ge b 52484540 with h1 | h1
        · rcases Nat.lt_or_ge b 52484520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0226 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0227 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52484560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0228 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0229 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52484620 with h5 | h5
        · rcases Nat.lt_or_ge b 52484600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0230 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0231 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0232 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52484700 with h9 | h9
      · rcases Nat.lt_or_ge b 52484680 with h8 | h8
        · rcases Nat.lt_or_ge b 52484660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0233 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0234 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0235 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52484740 with h11 | h11
        · rcases Nat.lt_or_ge b 52484720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0236 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0237 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0238 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52484880 with h18 | h18
    · rcases Nat.lt_or_ge b 52484820 with h15 | h15
      · rcases Nat.lt_or_ge b 52484800 with h14 | h14
        · rcases Nat.lt_or_ge b 52484780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0239 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0240 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0241 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52484860 with h17 | h17
        · rcases Nat.lt_or_ge b 52484840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0242 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0243 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0244 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52484940 with h21 | h21
      · rcases Nat.lt_or_ge b 52484920 with h20 | h20
        · rcases Nat.lt_or_ge b 52484900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0245 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0246 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0247 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52484980 with h23 | h23
        · rcases Nat.lt_or_ge b 52484960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0248 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0249 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0250 b hb (by omega) (by omega)
