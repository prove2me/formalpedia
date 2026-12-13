-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s60
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T10:53:36.324752+00:00
-- url     : https://prove2.me/submissions/2d6f397f-398d-4a00-b87d-682d3257e716

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_6f.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2951
import Theorems.hex_d8.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2952
import Theorems.hex_7f.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2953
import Theorems.hex_f5.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2954
import Theorems.hex_f6.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2955
import Theorems.hex_78.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2956
import Theorems.hex_05.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2957
import Theorems.hex_e2.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2958
import Theorems.hex_5c.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2959
import Theorems.hex_dd.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2960
import Theorems.hex_34.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2961
import Theorems.hex_1a.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2962
import Theorems.hex_51.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2963
import Theorems.hex_b9.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2964
import Theorems.hex_c5.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2965
import Theorems.hex_e6.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2966
import Theorems.hex_80.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2967
import Theorems.hex_55.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2968
import Theorems.hex_ec.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2969
import Theorems.hex_8c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2970
import Theorems.hex_d7.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2971
import Theorems.hex_eb.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2972
import Theorems.hex_7a.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2973
import Theorems.hex_7c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2974
import Theorems.hex_63.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2975
import Theorems.hex_c0.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2976
import Theorems.hex_a6.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2977
import Theorems.hex_d8.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2978
import Theorems.hex_b7.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2979
import Theorems.hex_87.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2980
import Theorems.hex_ce.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2981
import Theorems.hex_79.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2982
import Theorems.hex_68.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2983
import Theorems.hex_82.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2984
import Theorems.hex_65.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2985
import Theorems.hex_09.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2986
import Theorems.hex_7a.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2987
import Theorems.hex_39.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2988
import Theorems.hex_f5.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2989
import Theorems.hex_35.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2990
import Theorems.hex_b6.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2991
import Theorems.hex_a8.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2992
import Theorems.hex_61.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2993
import Theorems.hex_78.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2994
import Theorems.hex_aa.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2995
import Theorems.hex_69.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2996
import Theorems.hex_9c.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2997
import Theorems.hex_09.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2998
import Theorems.hex_b1.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2999
import Theorems.hex_33.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k3000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s60` (blocks [51429500, 51430000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51429500 <= b) (hhi : b < 51430000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51429750 with h24 | h24
  · rcases Nat.lt_or_ge b 51429630 with h12 | h12
    · rcases Nat.lt_or_ge b 51429570 with h6 | h6
      · rcases Nat.lt_or_ge b 51429540 with h3 | h3
        · rcases Nat.lt_or_ge b 51429520 with h1 | h1
          · rcases Nat.lt_or_ge b 51429510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2951 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2952 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51429530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2953 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2954 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429560 with h5 | h5
          · rcases Nat.lt_or_ge b 51429550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2955 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2956 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2957 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51429600 with h9 | h9
        · rcases Nat.lt_or_ge b 51429590 with h8 | h8
          · rcases Nat.lt_or_ge b 51429580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2958 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2959 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2960 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429620 with h11 | h11
          · rcases Nat.lt_or_ge b 51429610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2961 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2962 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2963 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51429690 with h18 | h18
      · rcases Nat.lt_or_ge b 51429660 with h15 | h15
        · rcases Nat.lt_or_ge b 51429650 with h14 | h14
          · rcases Nat.lt_or_ge b 51429640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2964 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2965 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2966 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429680 with h17 | h17
          · rcases Nat.lt_or_ge b 51429670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2967 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2968 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2969 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51429720 with h21 | h21
        · rcases Nat.lt_or_ge b 51429710 with h20 | h20
          · rcases Nat.lt_or_ge b 51429700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2970 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2971 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2972 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429740 with h23 | h23
          · rcases Nat.lt_or_ge b 51429730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2973 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2974 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2975 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51429880 with h37 | h37
    · rcases Nat.lt_or_ge b 51429820 with h31 | h31
      · rcases Nat.lt_or_ge b 51429790 with h28 | h28
        · rcases Nat.lt_or_ge b 51429770 with h26 | h26
          · rcases Nat.lt_or_ge b 51429760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2976 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2977 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51429780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2978 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2979 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429810 with h30 | h30
          · rcases Nat.lt_or_ge b 51429800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2980 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2981 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2982 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51429850 with h34 | h34
        · rcases Nat.lt_or_ge b 51429840 with h33 | h33
          · rcases Nat.lt_or_ge b 51429830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2983 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2984 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2985 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429870 with h36 | h36
          · rcases Nat.lt_or_ge b 51429860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2986 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2987 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2988 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51429940 with h43 | h43
      · rcases Nat.lt_or_ge b 51429910 with h40 | h40
        · rcases Nat.lt_or_ge b 51429900 with h39 | h39
          · rcases Nat.lt_or_ge b 51429890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2989 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2990 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2991 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429930 with h42 | h42
          · rcases Nat.lt_or_ge b 51429920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2992 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2993 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2994 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51429970 with h46 | h46
        · rcases Nat.lt_or_ge b 51429960 with h45 | h45
          · rcases Nat.lt_or_ge b 51429950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2995 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2996 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2997 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51429990 with h48 | h48
          · rcases Nat.lt_or_ge b 51429980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2998 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2999 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k3000 b hb (by omega) (by omega)
