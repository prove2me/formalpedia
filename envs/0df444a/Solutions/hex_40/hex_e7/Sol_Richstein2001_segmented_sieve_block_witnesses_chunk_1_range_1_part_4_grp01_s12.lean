-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s12
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T22:34:26.734282+00:00
-- url     : https://prove2.me/submissions/5cd008d2-d4fb-4646-ab3f-7722ca0be353

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_59.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0276
import Theorems.hex_31.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0277
import Theorems.hex_1b.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0278
import Theorems.hex_c8.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0279
import Theorems.hex_5c.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0280
import Theorems.hex_28.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0281
import Theorems.hex_8f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0282
import Theorems.hex_88.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0283
import Theorems.hex_a6.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0284
import Theorems.hex_af.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0285
import Theorems.hex_70.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0286
import Theorems.hex_74.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0287
import Theorems.hex_45.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0288
import Theorems.hex_c0.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0289
import Theorems.hex_63.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0290
import Theorems.hex_74.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0291
import Theorems.hex_7c.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0292
import Theorems.hex_0a.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0293
import Theorems.hex_c6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0294
import Theorems.hex_4c.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0295
import Theorems.hex_22.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0296
import Theorems.hex_04.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0297
import Theorems.hex_7c.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0298
import Theorems.hex_f8.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0299
import Theorems.hex_a1.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s12` (blocks [53005500, 53006000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53005500 <= b) (hhi : b < 53006000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53005760 with h12 | h12
  · rcases Nat.lt_or_ge b 53005640 with h6 | h6
    · rcases Nat.lt_or_ge b 53005580 with h3 | h3
      · rcases Nat.lt_or_ge b 53005540 with h1 | h1
        · rcases Nat.lt_or_ge b 53005520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0276 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0277 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53005560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0278 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0279 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53005620 with h5 | h5
        · rcases Nat.lt_or_ge b 53005600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0280 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0281 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0282 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53005700 with h9 | h9
      · rcases Nat.lt_or_ge b 53005680 with h8 | h8
        · rcases Nat.lt_or_ge b 53005660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0283 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0284 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0285 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53005740 with h11 | h11
        · rcases Nat.lt_or_ge b 53005720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0286 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0287 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0288 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53005880 with h18 | h18
    · rcases Nat.lt_or_ge b 53005820 with h15 | h15
      · rcases Nat.lt_or_ge b 53005800 with h14 | h14
        · rcases Nat.lt_or_ge b 53005780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0289 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0290 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0291 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53005860 with h17 | h17
        · rcases Nat.lt_or_ge b 53005840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0292 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0293 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0294 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53005940 with h21 | h21
      · rcases Nat.lt_or_ge b 53005920 with h20 | h20
        · rcases Nat.lt_or_ge b 53005900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0295 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0296 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0297 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53005980 with h23 | h23
        · rcases Nat.lt_or_ge b 53005960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0298 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0299 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0300 b hb (by omega) (by omega)
