-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s75
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T11:01:16.430147+00:00
-- url     : https://prove2.me/submissions/1ed87d0e-10d9-479e-8085-118feaecc3f3

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_44.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1851
import Theorems.hex_d9.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1852
import Theorems.hex_21.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1853
import Theorems.hex_97.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1854
import Theorems.hex_fa.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1855
import Theorems.hex_57.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1856
import Theorems.hex_58.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1857
import Theorems.hex_8a.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1858
import Theorems.hex_f3.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1859
import Theorems.hex_fc.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1860
import Theorems.hex_3e.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1861
import Theorems.hex_db.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1862
import Theorems.hex_18.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1863
import Theorems.hex_6c.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1864
import Theorems.hex_9c.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1865
import Theorems.hex_eb.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1866
import Theorems.hex_af.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1867
import Theorems.hex_43.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1868
import Theorems.hex_87.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1869
import Theorems.hex_fe.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1870
import Theorems.hex_72.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1871
import Theorems.hex_57.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1872
import Theorems.hex_ca.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1873
import Theorems.hex_de.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1874
import Theorems.hex_61.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1875

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s75` (blocks [52997000, 52997500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52997000 <= b) (hhi : b < 52997500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52997260 with h12 | h12
  · rcases Nat.lt_or_ge b 52997140 with h6 | h6
    · rcases Nat.lt_or_ge b 52997080 with h3 | h3
      · rcases Nat.lt_or_ge b 52997040 with h1 | h1
        · rcases Nat.lt_or_ge b 52997020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1851 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1852 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52997060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1853 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1854 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52997120 with h5 | h5
        · rcases Nat.lt_or_ge b 52997100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1855 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1856 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1857 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52997200 with h9 | h9
      · rcases Nat.lt_or_ge b 52997180 with h8 | h8
        · rcases Nat.lt_or_ge b 52997160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1858 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1859 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1860 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52997240 with h11 | h11
        · rcases Nat.lt_or_ge b 52997220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1861 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1862 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1863 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52997380 with h18 | h18
    · rcases Nat.lt_or_ge b 52997320 with h15 | h15
      · rcases Nat.lt_or_ge b 52997300 with h14 | h14
        · rcases Nat.lt_or_ge b 52997280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1864 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1865 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1866 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52997360 with h17 | h17
        · rcases Nat.lt_or_ge b 52997340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1867 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1868 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1869 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52997440 with h21 | h21
      · rcases Nat.lt_or_ge b 52997420 with h20 | h20
        · rcases Nat.lt_or_ge b 52997400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1870 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1871 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1872 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52997480 with h23 | h23
        · rcases Nat.lt_or_ge b 52997460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1873 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1874 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k1875 b hb (by omega) (by omega)
