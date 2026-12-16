-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s35
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:48:13.367424+00:00
-- url     : https://prove2.me/submissions/22009293-02a2-4a01-b565-1ef658d05cc9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_80.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0851
import Theorems.hex_3e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0852
import Theorems.hex_f4.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0853
import Theorems.hex_b7.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0854
import Theorems.hex_d9.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0855
import Theorems.hex_47.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0856
import Theorems.hex_97.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0857
import Theorems.hex_f1.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0858
import Theorems.hex_77.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0859
import Theorems.hex_9b.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0860
import Theorems.hex_40.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0861
import Theorems.hex_70.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0862
import Theorems.hex_90.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0863
import Theorems.hex_05.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0864
import Theorems.hex_4e.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0865
import Theorems.hex_95.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0866
import Theorems.hex_19.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0867
import Theorems.hex_69.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0868
import Theorems.hex_89.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0869
import Theorems.hex_1d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0870
import Theorems.hex_28.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0871
import Theorems.hex_89.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0872
import Theorems.hex_ce.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0873
import Theorems.hex_4a.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0874
import Theorems.hex_2d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0875

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s35` (blocks [52017000, 52017500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52017000 <= b) (hhi : b < 52017500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52017260 with h12 | h12
  · rcases Nat.lt_or_ge b 52017140 with h6 | h6
    · rcases Nat.lt_or_ge b 52017080 with h3 | h3
      · rcases Nat.lt_or_ge b 52017040 with h1 | h1
        · rcases Nat.lt_or_ge b 52017020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0851 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0852 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52017060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0853 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0854 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52017120 with h5 | h5
        · rcases Nat.lt_or_ge b 52017100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0855 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0856 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0857 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52017200 with h9 | h9
      · rcases Nat.lt_or_ge b 52017180 with h8 | h8
        · rcases Nat.lt_or_ge b 52017160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0858 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0859 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0860 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52017240 with h11 | h11
        · rcases Nat.lt_or_ge b 52017220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0861 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0862 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0863 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52017380 with h18 | h18
    · rcases Nat.lt_or_ge b 52017320 with h15 | h15
      · rcases Nat.lt_or_ge b 52017300 with h14 | h14
        · rcases Nat.lt_or_ge b 52017280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0864 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0865 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0866 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52017360 with h17 | h17
        · rcases Nat.lt_or_ge b 52017340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0867 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0868 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0869 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52017440 with h21 | h21
      · rcases Nat.lt_or_ge b 52017420 with h20 | h20
        · rcases Nat.lt_or_ge b 52017400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0870 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0871 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0872 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52017480 with h23 | h23
        · rcases Nat.lt_or_ge b 52017460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0873 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0874 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0875 b hb (by omega) (by omega)
