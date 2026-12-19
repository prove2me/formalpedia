-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s11
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T07:26:51.364384+00:00
-- url     : https://prove2.me/submissions/153a3180-689a-470f-bc40-729aeed2f13c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_08.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0251
import Theorems.hex_2d.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0252
import Theorems.hex_a7.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0253
import Theorems.hex_f5.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0254
import Theorems.hex_11.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0255
import Theorems.hex_ac.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0256
import Theorems.hex_39.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0257
import Theorems.hex_3f.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0258
import Theorems.hex_90.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0259
import Theorems.hex_24.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0260
import Theorems.hex_7d.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0261
import Theorems.hex_1a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0262
import Theorems.hex_a0.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0263
import Theorems.hex_23.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0264
import Theorems.hex_50.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0265
import Theorems.hex_9b.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0266
import Theorems.hex_97.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0267
import Theorems.hex_4f.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0268
import Theorems.hex_55.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0269
import Theorems.hex_cf.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0270
import Theorems.hex_9f.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0271
import Theorems.hex_a5.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0272
import Theorems.hex_10.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0273
import Theorems.hex_f5.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0274
import Theorems.hex_d2.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0275

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s11` (blocks [53205000, 53205500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53205000 <= b) (hhi : b < 53205500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53205260 with h12 | h12
  · rcases Nat.lt_or_ge b 53205140 with h6 | h6
    · rcases Nat.lt_or_ge b 53205080 with h3 | h3
      · rcases Nat.lt_or_ge b 53205040 with h1 | h1
        · rcases Nat.lt_or_ge b 53205020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0251 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0252 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53205060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0253 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0254 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53205120 with h5 | h5
        · rcases Nat.lt_or_ge b 53205100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0255 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0256 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0257 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53205200 with h9 | h9
      · rcases Nat.lt_or_ge b 53205180 with h8 | h8
        · rcases Nat.lt_or_ge b 53205160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0258 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0259 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0260 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53205240 with h11 | h11
        · rcases Nat.lt_or_ge b 53205220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0261 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0262 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0263 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53205380 with h18 | h18
    · rcases Nat.lt_or_ge b 53205320 with h15 | h15
      · rcases Nat.lt_or_ge b 53205300 with h14 | h14
        · rcases Nat.lt_or_ge b 53205280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0264 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0265 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0266 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53205360 with h17 | h17
        · rcases Nat.lt_or_ge b 53205340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0267 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0268 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0269 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53205440 with h21 | h21
      · rcases Nat.lt_or_ge b 53205420 with h20 | h20
        · rcases Nat.lt_or_ge b 53205400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0270 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0271 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0272 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53205480 with h23 | h23
        · rcases Nat.lt_or_ge b 53205460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0273 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0274 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0275 b hb (by omega) (by omega)
