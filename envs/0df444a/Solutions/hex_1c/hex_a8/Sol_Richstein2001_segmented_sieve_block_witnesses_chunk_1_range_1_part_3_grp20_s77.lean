-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s77
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:20:10.472623+00:00
-- url     : https://prove2.me/submissions/5783ae94-5f2b-47b6-8638-acb23f7b2f27
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_68.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1901
import Theorems.hex_54.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1902
import Theorems.hex_88.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1903
import Theorems.hex_e5.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1904
import Theorems.hex_96.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1905
import Theorems.hex_3d.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1906
import Theorems.hex_3d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1907
import Theorems.hex_3a.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1908
import Theorems.hex_a7.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1909
import Theorems.hex_30.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1910
import Theorems.hex_b9.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1911
import Theorems.hex_38.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1912
import Theorems.hex_4e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1913
import Theorems.hex_1b.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1914
import Theorems.hex_5f.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1915
import Theorems.hex_ed.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1916
import Theorems.hex_e2.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1917
import Theorems.hex_84.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1918
import Theorems.hex_5b.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1919
import Theorems.hex_55.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1920
import Theorems.hex_c8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1921
import Theorems.hex_c0.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1922
import Theorems.hex_c7.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1923
import Theorems.hex_ce.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1924
import Theorems.hex_46.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1925

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s77` (blocks [52798000, 52798500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52798000 <= b) (hhi : b < 52798500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52798260 with h12 | h12
  · rcases Nat.lt_or_ge b 52798140 with h6 | h6
    · rcases Nat.lt_or_ge b 52798080 with h3 | h3
      · rcases Nat.lt_or_ge b 52798040 with h1 | h1
        · rcases Nat.lt_or_ge b 52798020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1901 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1902 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52798060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1903 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1904 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798120 with h5 | h5
        · rcases Nat.lt_or_ge b 52798100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1905 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1906 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1907 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52798200 with h9 | h9
      · rcases Nat.lt_or_ge b 52798180 with h8 | h8
        · rcases Nat.lt_or_ge b 52798160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1908 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1909 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1910 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798240 with h11 | h11
        · rcases Nat.lt_or_ge b 52798220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1911 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1912 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1913 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52798380 with h18 | h18
    · rcases Nat.lt_or_ge b 52798320 with h15 | h15
      · rcases Nat.lt_or_ge b 52798300 with h14 | h14
        · rcases Nat.lt_or_ge b 52798280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1914 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1915 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1916 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798360 with h17 | h17
        · rcases Nat.lt_or_ge b 52798340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1917 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1918 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1919 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52798440 with h21 | h21
      · rcases Nat.lt_or_ge b 52798420 with h20 | h20
        · rcases Nat.lt_or_ge b 52798400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1920 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1921 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1922 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798480 with h23 | h23
        · rcases Nat.lt_or_ge b 52798460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1923 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1924 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1925 b hb (by omega) (by omega)
