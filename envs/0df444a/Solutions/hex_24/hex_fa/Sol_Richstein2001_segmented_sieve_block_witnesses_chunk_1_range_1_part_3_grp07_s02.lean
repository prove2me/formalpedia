-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s02
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:41:27.52977+00:00
-- url     : https://prove2.me/submissions/83b70bff-40d3-4bcc-bd96-6557c9d86c8c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0d.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0026
import Theorems.hex_cb.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0027
import Theorems.hex_1f.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0028
import Theorems.hex_5a.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0029
import Theorems.hex_f2.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0030
import Theorems.hex_2a.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0031
import Theorems.hex_67.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0032
import Theorems.hex_36.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0033
import Theorems.hex_9b.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0034
import Theorems.hex_f4.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0035
import Theorems.hex_12.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0036
import Theorems.hex_4b.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0037
import Theorems.hex_5d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0038
import Theorems.hex_61.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0039
import Theorems.hex_9d.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0040
import Theorems.hex_f8.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0041
import Theorems.hex_72.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0042
import Theorems.hex_ce.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0043
import Theorems.hex_67.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0044
import Theorems.hex_29.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0045
import Theorems.hex_ca.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0046
import Theorems.hex_bd.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0047
import Theorems.hex_3d.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0048
import Theorems.hex_f5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0049
import Theorems.hex_8f.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s02` (blocks [52240500, 52241000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52240500 <= b) (hhi : b < 52241000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52240760 with h12 | h12
  · rcases Nat.lt_or_ge b 52240640 with h6 | h6
    · rcases Nat.lt_or_ge b 52240580 with h3 | h3
      · rcases Nat.lt_or_ge b 52240540 with h1 | h1
        · rcases Nat.lt_or_ge b 52240520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52240560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52240620 with h5 | h5
        · rcases Nat.lt_or_ge b 52240600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52240700 with h9 | h9
      · rcases Nat.lt_or_ge b 52240680 with h8 | h8
        · rcases Nat.lt_or_ge b 52240660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52240740 with h11 | h11
        · rcases Nat.lt_or_ge b 52240720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52240880 with h18 | h18
    · rcases Nat.lt_or_ge b 52240820 with h15 | h15
      · rcases Nat.lt_or_ge b 52240800 with h14 | h14
        · rcases Nat.lt_or_ge b 52240780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52240860 with h17 | h17
        · rcases Nat.lt_or_ge b 52240840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52240940 with h21 | h21
      · rcases Nat.lt_or_ge b 52240920 with h20 | h20
        · rcases Nat.lt_or_ge b 52240900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52240980 with h23 | h23
        · rcases Nat.lt_or_ge b 52240960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0050 b hb (by omega) (by omega)
