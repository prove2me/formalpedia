-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s67
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:38:33.270242+00:00
-- url     : https://prove2.me/submissions/db2b9e06-ade3-4a95-b7b4-e4f2165aeb6e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1d.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1651
import Theorems.hex_55.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1652
import Theorems.hex_c8.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1653
import Theorems.hex_a9.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1654
import Theorems.hex_69.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1655
import Theorems.hex_05.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1656
import Theorems.hex_cf.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1657
import Theorems.hex_3f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1658
import Theorems.hex_83.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1659
import Theorems.hex_8d.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1660
import Theorems.hex_2e.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1661
import Theorems.hex_9c.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1662
import Theorems.hex_cd.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1663
import Theorems.hex_3c.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1664
import Theorems.hex_ac.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1665
import Theorems.hex_51.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1666
import Theorems.hex_d0.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1667
import Theorems.hex_14.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1668
import Theorems.hex_6c.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1669
import Theorems.hex_21.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1670
import Theorems.hex_23.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1671
import Theorems.hex_6e.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1672
import Theorems.hex_89.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1673
import Theorems.hex_2f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1674
import Theorems.hex_8c.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1675

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s67` (blocks [52673000, 52673500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52673000 <= b) (hhi : b < 52673500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52673260 with h12 | h12
  · rcases Nat.lt_or_ge b 52673140 with h6 | h6
    · rcases Nat.lt_or_ge b 52673080 with h3 | h3
      · rcases Nat.lt_or_ge b 52673040 with h1 | h1
        · rcases Nat.lt_or_ge b 52673020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1651 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1652 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52673060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1653 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1654 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52673120 with h5 | h5
        · rcases Nat.lt_or_ge b 52673100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1655 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1656 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1657 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52673200 with h9 | h9
      · rcases Nat.lt_or_ge b 52673180 with h8 | h8
        · rcases Nat.lt_or_ge b 52673160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1658 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1659 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1660 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52673240 with h11 | h11
        · rcases Nat.lt_or_ge b 52673220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1661 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1662 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1663 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52673380 with h18 | h18
    · rcases Nat.lt_or_ge b 52673320 with h15 | h15
      · rcases Nat.lt_or_ge b 52673300 with h14 | h14
        · rcases Nat.lt_or_ge b 52673280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1664 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1665 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1666 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52673360 with h17 | h17
        · rcases Nat.lt_or_ge b 52673340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1667 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1668 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1669 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52673440 with h21 | h21
      · rcases Nat.lt_or_ge b 52673420 with h20 | h20
        · rcases Nat.lt_or_ge b 52673400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1670 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1671 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1672 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52673480 with h23 | h23
        · rcases Nat.lt_or_ge b 52673460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1673 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1674 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1675 b hb (by omega) (by omega)
