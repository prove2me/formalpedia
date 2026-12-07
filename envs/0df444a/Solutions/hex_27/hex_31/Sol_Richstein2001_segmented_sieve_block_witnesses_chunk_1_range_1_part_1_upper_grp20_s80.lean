-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s80
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-07T04:32:11.426369+00:00
-- url     : https://prove2.me/submissions/1e82275f-8347-4668-8dbd-b305ef7d9414

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ea.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3951
import Theorems.hex_44.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3952
import Theorems.hex_8d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3953
import Theorems.hex_e2.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3954
import Theorems.hex_75.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3955
import Theorems.hex_f6.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3956
import Theorems.hex_17.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3957
import Theorems.hex_2e.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3958
import Theorems.hex_3d.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3959
import Theorems.hex_df.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3960
import Theorems.hex_fb.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3961
import Theorems.hex_8c.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3962
import Theorems.hex_ad.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3963
import Theorems.hex_bd.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3964
import Theorems.hex_10.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3965
import Theorems.hex_ab.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3966
import Theorems.hex_69.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3967
import Theorems.hex_42.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3968
import Theorems.hex_ed.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3969
import Theorems.hex_22.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3970
import Theorems.hex_75.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3971
import Theorems.hex_39.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3972
import Theorems.hex_c8.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3973
import Theorems.hex_a2.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3974
import Theorems.hex_c1.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3975
import Theorems.hex_dc.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3976
import Theorems.hex_93.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3977
import Theorems.hex_d0.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3978
import Theorems.hex_cb.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3979
import Theorems.hex_9e.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3980
import Theorems.hex_50.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3981
import Theorems.hex_15.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3982
import Theorems.hex_a9.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3983
import Theorems.hex_37.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3984
import Theorems.hex_35.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3985
import Theorems.hex_01.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3986
import Theorems.hex_ed.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3987
import Theorems.hex_2a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3988
import Theorems.hex_ea.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3989
import Theorems.hex_e1.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3990
import Theorems.hex_72.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3991
import Theorems.hex_16.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3992
import Theorems.hex_78.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3993
import Theorems.hex_8b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3994
import Theorems.hex_0f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3995
import Theorems.hex_9c.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3996
import Theorems.hex_0a.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3997
import Theorems.hex_3b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3998
import Theorems.hex_8f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3999
import Theorems.hex_45.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k4000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s80` (blocks [50990000, 50990500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50990000 <= b) (hhi : b < 50990500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50990250 with h24 | h24
  · rcases Nat.lt_or_ge b 50990130 with h12 | h12
    · rcases Nat.lt_or_ge b 50990070 with h6 | h6
      · rcases Nat.lt_or_ge b 50990040 with h3 | h3
        · rcases Nat.lt_or_ge b 50990020 with h1 | h1
          · rcases Nat.lt_or_ge b 50990010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3951 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3952 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50990030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3953 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3954 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990060 with h5 | h5
          · rcases Nat.lt_or_ge b 50990050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3955 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3956 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3957 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50990100 with h9 | h9
        · rcases Nat.lt_or_ge b 50990090 with h8 | h8
          · rcases Nat.lt_or_ge b 50990080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3958 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3959 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3960 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990120 with h11 | h11
          · rcases Nat.lt_or_ge b 50990110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3961 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3962 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3963 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50990190 with h18 | h18
      · rcases Nat.lt_or_ge b 50990160 with h15 | h15
        · rcases Nat.lt_or_ge b 50990150 with h14 | h14
          · rcases Nat.lt_or_ge b 50990140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3964 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3965 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3966 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990180 with h17 | h17
          · rcases Nat.lt_or_ge b 50990170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3967 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3968 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3969 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50990220 with h21 | h21
        · rcases Nat.lt_or_ge b 50990210 with h20 | h20
          · rcases Nat.lt_or_ge b 50990200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3970 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3971 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3972 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990240 with h23 | h23
          · rcases Nat.lt_or_ge b 50990230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3973 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3974 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3975 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50990380 with h37 | h37
    · rcases Nat.lt_or_ge b 50990320 with h31 | h31
      · rcases Nat.lt_or_ge b 50990290 with h28 | h28
        · rcases Nat.lt_or_ge b 50990270 with h26 | h26
          · rcases Nat.lt_or_ge b 50990260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3976 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3977 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50990280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3978 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3979 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990310 with h30 | h30
          · rcases Nat.lt_or_ge b 50990300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3980 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3981 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3982 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50990350 with h34 | h34
        · rcases Nat.lt_or_ge b 50990340 with h33 | h33
          · rcases Nat.lt_or_ge b 50990330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3983 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3984 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3985 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990370 with h36 | h36
          · rcases Nat.lt_or_ge b 50990360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3986 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3987 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3988 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50990440 with h43 | h43
      · rcases Nat.lt_or_ge b 50990410 with h40 | h40
        · rcases Nat.lt_or_ge b 50990400 with h39 | h39
          · rcases Nat.lt_or_ge b 50990390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3989 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3990 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3991 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990430 with h42 | h42
          · rcases Nat.lt_or_ge b 50990420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3992 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3993 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3994 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50990470 with h46 | h46
        · rcases Nat.lt_or_ge b 50990460 with h45 | h45
          · rcases Nat.lt_or_ge b 50990450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3995 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3996 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3997 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50990490 with h48 | h48
          · rcases Nat.lt_or_ge b 50990480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3998 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3999 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k4000 b hb (by omega) (by omega)
