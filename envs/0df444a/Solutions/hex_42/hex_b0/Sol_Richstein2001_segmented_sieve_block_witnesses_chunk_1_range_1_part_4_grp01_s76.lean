-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s76
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T00:12:43.915948+00:00
-- url     : https://prove2.me/submissions/c381fde6-9f03-4e7c-a91e-20028192956a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_76.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1876
import Theorems.hex_e0.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1877
import Theorems.hex_7c.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1878
import Theorems.hex_2d.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1879
import Theorems.hex_0d.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1880
import Theorems.hex_33.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1881
import Theorems.hex_e7.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1882
import Theorems.hex_21.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1883
import Theorems.hex_d2.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1884
import Theorems.hex_35.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1885
import Theorems.hex_7e.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1886
import Theorems.hex_5a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1887
import Theorems.hex_a6.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1888
import Theorems.hex_b2.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1889
import Theorems.hex_1d.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1890
import Theorems.hex_68.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1891
import Theorems.hex_b8.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1892
import Theorems.hex_e4.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1893
import Theorems.hex_d1.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1894
import Theorems.hex_62.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1895
import Theorems.hex_79.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1896
import Theorems.hex_6e.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1897
import Theorems.hex_af.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1898
import Theorems.hex_a4.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1899
import Theorems.hex_8c.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s76` (blocks [53037500, 53038000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53037500 <= b) (hhi : b < 53038000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53037760 with h12 | h12
  · rcases Nat.lt_or_ge b 53037640 with h6 | h6
    · rcases Nat.lt_or_ge b 53037580 with h3 | h3
      · rcases Nat.lt_or_ge b 53037540 with h1 | h1
        · rcases Nat.lt_or_ge b 53037520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1876 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1877 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53037560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1878 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1879 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53037620 with h5 | h5
        · rcases Nat.lt_or_ge b 53037600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1880 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1881 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1882 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53037700 with h9 | h9
      · rcases Nat.lt_or_ge b 53037680 with h8 | h8
        · rcases Nat.lt_or_ge b 53037660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1883 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1884 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1885 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53037740 with h11 | h11
        · rcases Nat.lt_or_ge b 53037720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1886 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1887 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1888 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53037880 with h18 | h18
    · rcases Nat.lt_or_ge b 53037820 with h15 | h15
      · rcases Nat.lt_or_ge b 53037800 with h14 | h14
        · rcases Nat.lt_or_ge b 53037780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1889 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1890 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1891 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53037860 with h17 | h17
        · rcases Nat.lt_or_ge b 53037840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1892 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1893 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1894 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53037940 with h21 | h21
      · rcases Nat.lt_or_ge b 53037920 with h20 | h20
        · rcases Nat.lt_or_ge b 53037900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1895 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1896 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1897 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53037980 with h23 | h23
        · rcases Nat.lt_or_ge b 53037960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1898 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1899 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1900 b hb (by omega) (by omega)
