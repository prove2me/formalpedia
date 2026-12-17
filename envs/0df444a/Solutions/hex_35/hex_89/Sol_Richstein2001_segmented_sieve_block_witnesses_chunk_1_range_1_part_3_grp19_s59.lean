-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s59
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:29:28.142172+00:00
-- url     : https://prove2.me/submissions/337f02aa-05b5-41e0-9985-a5e2c4b67df2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ac.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1451
import Theorems.hex_c8.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1452
import Theorems.hex_ff.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1453
import Theorems.hex_ce.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1454
import Theorems.hex_db.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1455
import Theorems.hex_7f.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1456
import Theorems.hex_a1.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1457
import Theorems.hex_f9.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1458
import Theorems.hex_54.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1459
import Theorems.hex_ad.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1460
import Theorems.hex_d1.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1461
import Theorems.hex_f0.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1462
import Theorems.hex_b4.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1463
import Theorems.hex_aa.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1464
import Theorems.hex_1c.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1465
import Theorems.hex_ee.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1466
import Theorems.hex_6a.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1467
import Theorems.hex_05.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1468
import Theorems.hex_f7.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1469
import Theorems.hex_1a.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1470
import Theorems.hex_b3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1471
import Theorems.hex_58.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1472
import Theorems.hex_5d.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1473
import Theorems.hex_76.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1474
import Theorems.hex_0d.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1475

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s59` (blocks [52749000, 52749500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52749000 <= b) (hhi : b < 52749500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52749260 with h12 | h12
  · rcases Nat.lt_or_ge b 52749140 with h6 | h6
    · rcases Nat.lt_or_ge b 52749080 with h3 | h3
      · rcases Nat.lt_or_ge b 52749040 with h1 | h1
        · rcases Nat.lt_or_ge b 52749020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1451 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1452 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52749060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1453 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1454 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52749120 with h5 | h5
        · rcases Nat.lt_or_ge b 52749100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1455 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1456 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1457 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52749200 with h9 | h9
      · rcases Nat.lt_or_ge b 52749180 with h8 | h8
        · rcases Nat.lt_or_ge b 52749160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1458 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1459 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1460 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52749240 with h11 | h11
        · rcases Nat.lt_or_ge b 52749220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1461 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1462 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1463 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52749380 with h18 | h18
    · rcases Nat.lt_or_ge b 52749320 with h15 | h15
      · rcases Nat.lt_or_ge b 52749300 with h14 | h14
        · rcases Nat.lt_or_ge b 52749280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1464 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1465 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1466 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52749360 with h17 | h17
        · rcases Nat.lt_or_ge b 52749340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1467 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1468 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1469 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52749440 with h21 | h21
      · rcases Nat.lt_or_ge b 52749420 with h20 | h20
        · rcases Nat.lt_or_ge b 52749400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1470 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1471 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1472 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52749480 with h23 | h23
        · rcases Nat.lt_or_ge b 52749460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1473 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1474 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1475 b hb (by omega) (by omega)
