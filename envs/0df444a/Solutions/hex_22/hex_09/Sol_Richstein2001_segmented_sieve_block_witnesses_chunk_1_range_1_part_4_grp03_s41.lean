-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s41
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T01:34:36.126374+00:00
-- url     : https://prove2.me/submissions/df903f49-c21a-441e-bab2-051cb44040bc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_19.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1001
import Theorems.hex_95.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1002
import Theorems.hex_3a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1003
import Theorems.hex_05.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1004
import Theorems.hex_a7.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1005
import Theorems.hex_55.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1006
import Theorems.hex_ed.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1007
import Theorems.hex_9d.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1008
import Theorems.hex_07.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1009
import Theorems.hex_2d.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1010
import Theorems.hex_cf.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1011
import Theorems.hex_01.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1012
import Theorems.hex_8d.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1013
import Theorems.hex_25.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1014
import Theorems.hex_5c.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1015
import Theorems.hex_b4.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1016
import Theorems.hex_9d.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1017
import Theorems.hex_c1.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1018
import Theorems.hex_00.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1019
import Theorems.hex_77.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1020
import Theorems.hex_1b.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1021
import Theorems.hex_b5.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1022
import Theorems.hex_83.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1023
import Theorems.hex_2a.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1024
import Theorems.hex_11.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1025

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s41` (blocks [53100000, 53100500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53100000 <= b) (hhi : b < 53100500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53100260 with h12 | h12
  · rcases Nat.lt_or_ge b 53100140 with h6 | h6
    · rcases Nat.lt_or_ge b 53100080 with h3 | h3
      · rcases Nat.lt_or_ge b 53100040 with h1 | h1
        · rcases Nat.lt_or_ge b 53100020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1001 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1002 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53100060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1003 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1004 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53100120 with h5 | h5
        · rcases Nat.lt_or_ge b 53100100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1005 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1006 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1007 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53100200 with h9 | h9
      · rcases Nat.lt_or_ge b 53100180 with h8 | h8
        · rcases Nat.lt_or_ge b 53100160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1008 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1009 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1010 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53100240 with h11 | h11
        · rcases Nat.lt_or_ge b 53100220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1011 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1012 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1013 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53100380 with h18 | h18
    · rcases Nat.lt_or_ge b 53100320 with h15 | h15
      · rcases Nat.lt_or_ge b 53100300 with h14 | h14
        · rcases Nat.lt_or_ge b 53100280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1014 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1015 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1016 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53100360 with h17 | h17
        · rcases Nat.lt_or_ge b 53100340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1017 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1018 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1019 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53100440 with h21 | h21
      · rcases Nat.lt_or_ge b 53100420 with h20 | h20
        · rcases Nat.lt_or_ge b 53100400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1020 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1021 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1022 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53100480 with h23 | h23
        · rcases Nat.lt_or_ge b 53100460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1023 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1024 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k1025 b hb (by omega) (by omega)
