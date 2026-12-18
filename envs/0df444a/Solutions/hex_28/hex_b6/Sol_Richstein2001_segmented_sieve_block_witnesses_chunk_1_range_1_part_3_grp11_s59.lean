-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s59
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T04:44:49.805197+00:00
-- url     : https://prove2.me/submissions/323d9f36-66dd-4d44-bf93-b4ed106224fd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ac.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1451
import Theorems.hex_6e.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1452
import Theorems.hex_03.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1453
import Theorems.hex_35.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1454
import Theorems.hex_c9.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1455
import Theorems.hex_e1.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1456
import Theorems.hex_fc.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1457
import Theorems.hex_11.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1458
import Theorems.hex_52.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1459
import Theorems.hex_4f.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1460
import Theorems.hex_99.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1461
import Theorems.hex_a0.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1462
import Theorems.hex_2b.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1463
import Theorems.hex_6f.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1464
import Theorems.hex_04.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1465
import Theorems.hex_78.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1466
import Theorems.hex_01.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1467
import Theorems.hex_07.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1468
import Theorems.hex_2c.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1469
import Theorems.hex_ca.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1470
import Theorems.hex_d2.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1471
import Theorems.hex_e6.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1472
import Theorems.hex_b6.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1473
import Theorems.hex_fe.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1474
import Theorems.hex_fa.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1475

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s59` (blocks [52429000, 52429500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52429000 <= b) (hhi : b < 52429500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52429260 with h12 | h12
  · rcases Nat.lt_or_ge b 52429140 with h6 | h6
    · rcases Nat.lt_or_ge b 52429080 with h3 | h3
      · rcases Nat.lt_or_ge b 52429040 with h1 | h1
        · rcases Nat.lt_or_ge b 52429020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1451 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1452 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52429060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1453 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1454 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52429120 with h5 | h5
        · rcases Nat.lt_or_ge b 52429100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1455 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1456 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1457 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52429200 with h9 | h9
      · rcases Nat.lt_or_ge b 52429180 with h8 | h8
        · rcases Nat.lt_or_ge b 52429160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1458 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1459 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1460 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52429240 with h11 | h11
        · rcases Nat.lt_or_ge b 52429220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1461 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1462 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1463 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52429380 with h18 | h18
    · rcases Nat.lt_or_ge b 52429320 with h15 | h15
      · rcases Nat.lt_or_ge b 52429300 with h14 | h14
        · rcases Nat.lt_or_ge b 52429280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1464 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1465 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1466 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52429360 with h17 | h17
        · rcases Nat.lt_or_ge b 52429340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1467 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1468 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1469 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52429440 with h21 | h21
      · rcases Nat.lt_or_ge b 52429420 with h20 | h20
        · rcases Nat.lt_or_ge b 52429400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1470 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1471 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1472 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52429480 with h23 | h23
        · rcases Nat.lt_or_ge b 52429460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1473 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1474 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1475 b hb (by omega) (by omega)
