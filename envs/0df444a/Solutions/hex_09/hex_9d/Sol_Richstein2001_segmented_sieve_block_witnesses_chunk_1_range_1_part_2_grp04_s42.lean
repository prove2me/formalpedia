-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-10T23:19:58.185319+00:00
-- url     : https://prove2.me/submissions/55169eeb-e191-4767-b724-76c04edb6bd4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_6f.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2051
import Theorems.hex_ef.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2052
import Theorems.hex_b3.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2053
import Theorems.hex_03.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2054
import Theorems.hex_2c.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2055
import Theorems.hex_a9.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2056
import Theorems.hex_d8.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2057
import Theorems.hex_a5.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2058
import Theorems.hex_ee.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2059
import Theorems.hex_32.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2060
import Theorems.hex_9f.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2061
import Theorems.hex_87.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2062
import Theorems.hex_a5.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2063
import Theorems.hex_29.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2064
import Theorems.hex_bc.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2065
import Theorems.hex_ff.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2066
import Theorems.hex_16.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2067
import Theorems.hex_4f.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2068
import Theorems.hex_bd.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2069
import Theorems.hex_d9.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2070
import Theorems.hex_0d.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2071
import Theorems.hex_81.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2072
import Theorems.hex_ce.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2073
import Theorems.hex_d5.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2074
import Theorems.hex_c3.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2075
import Theorems.hex_84.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2076
import Theorems.hex_78.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2077
import Theorems.hex_0a.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2078
import Theorems.hex_9b.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2079
import Theorems.hex_e4.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2080
import Theorems.hex_a4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2081
import Theorems.hex_04.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2082
import Theorems.hex_98.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2083
import Theorems.hex_b5.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2084
import Theorems.hex_5a.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2085
import Theorems.hex_de.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2086
import Theorems.hex_a1.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2087
import Theorems.hex_d6.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2088
import Theorems.hex_ff.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2089
import Theorems.hex_6b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2090
import Theorems.hex_7d.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2091
import Theorems.hex_9f.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2092
import Theorems.hex_35.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2093
import Theorems.hex_20.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2094
import Theorems.hex_90.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2095
import Theorems.hex_79.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2096
import Theorems.hex_03.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2097
import Theorems.hex_3a.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2098
import Theorems.hex_2e.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2099
import Theorems.hex_83.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s42` (blocks [51140500, 51141000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51140500 <= b) (hhi : b < 51141000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51140750 with h24 | h24
  · rcases Nat.lt_or_ge b 51140630 with h12 | h12
    · rcases Nat.lt_or_ge b 51140570 with h6 | h6
      · rcases Nat.lt_or_ge b 51140540 with h3 | h3
        · rcases Nat.lt_or_ge b 51140520 with h1 | h1
          · rcases Nat.lt_or_ge b 51140510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51140530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140560 with h5 | h5
          · rcases Nat.lt_or_ge b 51140550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51140600 with h9 | h9
        · rcases Nat.lt_or_ge b 51140590 with h8 | h8
          · rcases Nat.lt_or_ge b 51140580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140620 with h11 | h11
          · rcases Nat.lt_or_ge b 51140610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51140690 with h18 | h18
      · rcases Nat.lt_or_ge b 51140660 with h15 | h15
        · rcases Nat.lt_or_ge b 51140650 with h14 | h14
          · rcases Nat.lt_or_ge b 51140640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140680 with h17 | h17
          · rcases Nat.lt_or_ge b 51140670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51140720 with h21 | h21
        · rcases Nat.lt_or_ge b 51140710 with h20 | h20
          · rcases Nat.lt_or_ge b 51140700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140740 with h23 | h23
          · rcases Nat.lt_or_ge b 51140730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51140880 with h37 | h37
    · rcases Nat.lt_or_ge b 51140820 with h31 | h31
      · rcases Nat.lt_or_ge b 51140790 with h28 | h28
        · rcases Nat.lt_or_ge b 51140770 with h26 | h26
          · rcases Nat.lt_or_ge b 51140760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51140780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140810 with h30 | h30
          · rcases Nat.lt_or_ge b 51140800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51140850 with h34 | h34
        · rcases Nat.lt_or_ge b 51140840 with h33 | h33
          · rcases Nat.lt_or_ge b 51140830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140870 with h36 | h36
          · rcases Nat.lt_or_ge b 51140860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51140940 with h43 | h43
      · rcases Nat.lt_or_ge b 51140910 with h40 | h40
        · rcases Nat.lt_or_ge b 51140900 with h39 | h39
          · rcases Nat.lt_or_ge b 51140890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140930 with h42 | h42
          · rcases Nat.lt_or_ge b 51140920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51140970 with h46 | h46
        · rcases Nat.lt_or_ge b 51140960 with h45 | h45
          · rcases Nat.lt_or_ge b 51140950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51140990 with h48 | h48
          · rcases Nat.lt_or_ge b 51140980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2100 b hb (by omega) (by omega)
