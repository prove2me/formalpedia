-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s14
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T00:03:25.244699+00:00
-- url     : https://prove2.me/submissions/394a26c0-5cbd-4c31-943f-cf03fde0d5cd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_74.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0326
import Theorems.hex_04.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0327
import Theorems.hex_d6.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0328
import Theorems.hex_17.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0329
import Theorems.hex_aa.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0330
import Theorems.hex_23.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0331
import Theorems.hex_bf.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0332
import Theorems.hex_6f.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0333
import Theorems.hex_c9.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0334
import Theorems.hex_2a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0335
import Theorems.hex_f2.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0336
import Theorems.hex_1a.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0337
import Theorems.hex_5d.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0338
import Theorems.hex_d1.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0339
import Theorems.hex_7c.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0340
import Theorems.hex_3d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0341
import Theorems.hex_72.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0342
import Theorems.hex_7d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0343
import Theorems.hex_c5.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0344
import Theorems.hex_ad.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0345
import Theorems.hex_cd.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0346
import Theorems.hex_ae.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0347
import Theorems.hex_97.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0348
import Theorems.hex_d0.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0349
import Theorems.hex_dd.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s14` (blocks [53086500, 53087000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53086500 <= b) (hhi : b < 53087000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53086760 with h12 | h12
  · rcases Nat.lt_or_ge b 53086640 with h6 | h6
    · rcases Nat.lt_or_ge b 53086580 with h3 | h3
      · rcases Nat.lt_or_ge b 53086540 with h1 | h1
        · rcases Nat.lt_or_ge b 53086520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0326 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0327 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53086560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0328 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0329 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53086620 with h5 | h5
        · rcases Nat.lt_or_ge b 53086600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0330 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0331 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0332 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53086700 with h9 | h9
      · rcases Nat.lt_or_ge b 53086680 with h8 | h8
        · rcases Nat.lt_or_ge b 53086660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0333 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0334 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0335 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53086740 with h11 | h11
        · rcases Nat.lt_or_ge b 53086720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0336 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0337 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0338 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53086880 with h18 | h18
    · rcases Nat.lt_or_ge b 53086820 with h15 | h15
      · rcases Nat.lt_or_ge b 53086800 with h14 | h14
        · rcases Nat.lt_or_ge b 53086780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0339 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0340 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0341 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53086860 with h17 | h17
        · rcases Nat.lt_or_ge b 53086840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0342 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0343 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0344 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53086940 with h21 | h21
      · rcases Nat.lt_or_ge b 53086920 with h20 | h20
        · rcases Nat.lt_or_ge b 53086900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0345 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0346 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0347 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53086980 with h23 | h23
        · rcases Nat.lt_or_ge b 53086960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0348 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0349 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0350 b hb (by omega) (by omega)
