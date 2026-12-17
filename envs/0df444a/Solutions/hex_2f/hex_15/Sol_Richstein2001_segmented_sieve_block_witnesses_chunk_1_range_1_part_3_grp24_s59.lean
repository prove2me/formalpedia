-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s59
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T09:10:10.677394+00:00
-- url     : https://prove2.me/submissions/30c5c186-f1ed-4e57-95f2-0ff34e3204fa

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ce.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1451
import Theorems.hex_fa.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1452
import Theorems.hex_a0.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1453
import Theorems.hex_ff.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1454
import Theorems.hex_e2.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1455
import Theorems.hex_e7.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1456
import Theorems.hex_22.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1457
import Theorems.hex_aa.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1458
import Theorems.hex_41.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1459
import Theorems.hex_2a.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1460
import Theorems.hex_ce.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1461
import Theorems.hex_21.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1462
import Theorems.hex_93.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1463
import Theorems.hex_b9.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1464
import Theorems.hex_75.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1465
import Theorems.hex_58.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1466
import Theorems.hex_44.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1467
import Theorems.hex_03.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1468
import Theorems.hex_70.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1469
import Theorems.hex_86.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1470
import Theorems.hex_15.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1471
import Theorems.hex_2a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1472
import Theorems.hex_41.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1473
import Theorems.hex_4a.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1474
import Theorems.hex_8e.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1475

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s59` (blocks [52949000, 52949500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52949000 <= b) (hhi : b < 52949500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52949260 with h12 | h12
  · rcases Nat.lt_or_ge b 52949140 with h6 | h6
    · rcases Nat.lt_or_ge b 52949080 with h3 | h3
      · rcases Nat.lt_or_ge b 52949040 with h1 | h1
        · rcases Nat.lt_or_ge b 52949020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1451 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1452 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52949060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1453 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1454 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52949120 with h5 | h5
        · rcases Nat.lt_or_ge b 52949100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1455 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1456 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1457 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52949200 with h9 | h9
      · rcases Nat.lt_or_ge b 52949180 with h8 | h8
        · rcases Nat.lt_or_ge b 52949160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1458 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1459 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1460 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52949240 with h11 | h11
        · rcases Nat.lt_or_ge b 52949220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1461 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1462 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1463 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52949380 with h18 | h18
    · rcases Nat.lt_or_ge b 52949320 with h15 | h15
      · rcases Nat.lt_or_ge b 52949300 with h14 | h14
        · rcases Nat.lt_or_ge b 52949280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1464 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1465 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1466 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52949360 with h17 | h17
        · rcases Nat.lt_or_ge b 52949340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1467 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1468 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1469 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52949440 with h21 | h21
      · rcases Nat.lt_or_ge b 52949420 with h20 | h20
        · rcases Nat.lt_or_ge b 52949400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1470 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1471 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1472 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52949480 with h23 | h23
        · rcases Nat.lt_or_ge b 52949460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1473 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1474 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1475 b hb (by omega) (by omega)
