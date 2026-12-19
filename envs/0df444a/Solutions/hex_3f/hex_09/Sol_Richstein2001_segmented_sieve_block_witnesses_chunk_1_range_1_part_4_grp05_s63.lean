-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s63
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T09:11:59.049816+00:00
-- url     : https://prove2.me/submissions/c9a6a485-dddb-4c07-9066-6f95e0a1b306

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d4.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1551
import Theorems.hex_b1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1552
import Theorems.hex_a2.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1553
import Theorems.hex_b5.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1554
import Theorems.hex_14.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1555
import Theorems.hex_c5.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1556
import Theorems.hex_77.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1557
import Theorems.hex_53.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1558
import Theorems.hex_28.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1559
import Theorems.hex_e3.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1560
import Theorems.hex_01.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1561
import Theorems.hex_5c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1562
import Theorems.hex_03.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1563
import Theorems.hex_48.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1564
import Theorems.hex_fc.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1565
import Theorems.hex_92.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1566
import Theorems.hex_2f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1567
import Theorems.hex_4f.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1568
import Theorems.hex_68.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1569
import Theorems.hex_7b.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1570
import Theorems.hex_6a.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1571
import Theorems.hex_0c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1572
import Theorems.hex_c9.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1573
import Theorems.hex_c9.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1574
import Theorems.hex_d1.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1575

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s63` (blocks [53191000, 53191500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53191000 <= b) (hhi : b < 53191500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53191260 with h12 | h12
  · rcases Nat.lt_or_ge b 53191140 with h6 | h6
    · rcases Nat.lt_or_ge b 53191080 with h3 | h3
      · rcases Nat.lt_or_ge b 53191040 with h1 | h1
        · rcases Nat.lt_or_ge b 53191020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1551 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1552 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53191060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1553 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1554 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53191120 with h5 | h5
        · rcases Nat.lt_or_ge b 53191100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1555 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1556 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1557 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53191200 with h9 | h9
      · rcases Nat.lt_or_ge b 53191180 with h8 | h8
        · rcases Nat.lt_or_ge b 53191160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1558 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1559 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1560 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53191240 with h11 | h11
        · rcases Nat.lt_or_ge b 53191220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1561 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1562 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1563 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53191380 with h18 | h18
    · rcases Nat.lt_or_ge b 53191320 with h15 | h15
      · rcases Nat.lt_or_ge b 53191300 with h14 | h14
        · rcases Nat.lt_or_ge b 53191280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1564 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1565 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1566 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53191360 with h17 | h17
        · rcases Nat.lt_or_ge b 53191340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1567 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1568 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1569 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53191440 with h21 | h21
      · rcases Nat.lt_or_ge b 53191420 with h20 | h20
        · rcases Nat.lt_or_ge b 53191400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1570 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1571 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1572 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53191480 with h23 | h23
        · rcases Nat.lt_or_ge b 53191460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1573 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1574 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1575 b hb (by omega) (by omega)
