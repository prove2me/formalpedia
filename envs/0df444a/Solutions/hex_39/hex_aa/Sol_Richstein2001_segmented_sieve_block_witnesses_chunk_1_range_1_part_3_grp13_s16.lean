-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s16
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T00:16:14.019814+00:00
-- url     : https://prove2.me/submissions/00553e1c-910c-4958-b2fa-ade9b2ce1ba8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5c.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0376
import Theorems.hex_c1.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0377
import Theorems.hex_65.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0378
import Theorems.hex_87.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0379
import Theorems.hex_4f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0380
import Theorems.hex_ff.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0381
import Theorems.hex_96.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0382
import Theorems.hex_43.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0383
import Theorems.hex_15.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0384
import Theorems.hex_08.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0385
import Theorems.hex_d2.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0386
import Theorems.hex_68.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0387
import Theorems.hex_63.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0388
import Theorems.hex_52.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0389
import Theorems.hex_74.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0390
import Theorems.hex_cd.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0391
import Theorems.hex_15.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0392
import Theorems.hex_41.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0393
import Theorems.hex_81.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0394
import Theorems.hex_b1.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0395
import Theorems.hex_ec.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0396
import Theorems.hex_f7.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0397
import Theorems.hex_2d.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0398
import Theorems.hex_b4.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0399
import Theorems.hex_01.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s16` (blocks [52487500, 52488000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52487500 <= b) (hhi : b < 52488000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52487760 with h12 | h12
  · rcases Nat.lt_or_ge b 52487640 with h6 | h6
    · rcases Nat.lt_or_ge b 52487580 with h3 | h3
      · rcases Nat.lt_or_ge b 52487540 with h1 | h1
        · rcases Nat.lt_or_ge b 52487520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0376 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0377 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52487560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0378 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0379 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52487620 with h5 | h5
        · rcases Nat.lt_or_ge b 52487600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0380 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0381 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0382 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52487700 with h9 | h9
      · rcases Nat.lt_or_ge b 52487680 with h8 | h8
        · rcases Nat.lt_or_ge b 52487660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0383 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0384 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0385 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52487740 with h11 | h11
        · rcases Nat.lt_or_ge b 52487720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0386 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0387 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0388 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52487880 with h18 | h18
    · rcases Nat.lt_or_ge b 52487820 with h15 | h15
      · rcases Nat.lt_or_ge b 52487800 with h14 | h14
        · rcases Nat.lt_or_ge b 52487780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0389 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0390 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0391 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52487860 with h17 | h17
        · rcases Nat.lt_or_ge b 52487840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0392 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0393 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0394 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52487940 with h21 | h21
      · rcases Nat.lt_or_ge b 52487920 with h20 | h20
        · rcases Nat.lt_or_ge b 52487900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0395 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0396 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0397 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52487980 with h23 | h23
        · rcases Nat.lt_or_ge b 52487960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0398 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0399 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0400 b hb (by omega) (by omega)
