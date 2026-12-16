-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s40
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T15:32:19.75555+00:00
-- url     : https://prove2.me/submissions/fd9424ad-61f4-4c12-a264-e15f7f6b76b1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0976
import Theorems.hex_f3.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0977
import Theorems.hex_f5.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0978
import Theorems.hex_f9.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0979
import Theorems.hex_b5.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0980
import Theorems.hex_de.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0981
import Theorems.hex_bc.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0982
import Theorems.hex_49.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0983
import Theorems.hex_c8.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0984
import Theorems.hex_16.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0985
import Theorems.hex_d1.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0986
import Theorems.hex_5e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0987
import Theorems.hex_8f.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0988
import Theorems.hex_49.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0989
import Theorems.hex_6a.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0990
import Theorems.hex_59.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0991
import Theorems.hex_7f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0992
import Theorems.hex_13.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0993
import Theorems.hex_3b.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0994
import Theorems.hex_30.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0995
import Theorems.hex_45.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0996
import Theorems.hex_c7.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0997
import Theorems.hex_9c.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0998
import Theorems.hex_8c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0999
import Theorems.hex_b1.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s40` (blocks [52819500, 52820000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52819500 <= b) (hhi : b < 52820000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52819760 with h12 | h12
  · rcases Nat.lt_or_ge b 52819640 with h6 | h6
    · rcases Nat.lt_or_ge b 52819580 with h3 | h3
      · rcases Nat.lt_or_ge b 52819540 with h1 | h1
        · rcases Nat.lt_or_ge b 52819520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0976 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0977 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52819560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0978 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0979 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52819620 with h5 | h5
        · rcases Nat.lt_or_ge b 52819600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0980 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0981 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0982 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52819700 with h9 | h9
      · rcases Nat.lt_or_ge b 52819680 with h8 | h8
        · rcases Nat.lt_or_ge b 52819660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0983 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0984 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0985 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52819740 with h11 | h11
        · rcases Nat.lt_or_ge b 52819720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0986 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0987 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0988 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52819880 with h18 | h18
    · rcases Nat.lt_or_ge b 52819820 with h15 | h15
      · rcases Nat.lt_or_ge b 52819800 with h14 | h14
        · rcases Nat.lt_or_ge b 52819780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0989 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0990 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0991 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52819860 with h17 | h17
        · rcases Nat.lt_or_ge b 52819840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0992 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0993 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0994 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52819940 with h21 | h21
      · rcases Nat.lt_or_ge b 52819920 with h20 | h20
        · rcases Nat.lt_or_ge b 52819900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0995 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0996 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0997 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52819980 with h23 | h23
        · rcases Nat.lt_or_ge b 52819960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0998 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0999 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1000 b hb (by omega) (by omega)
