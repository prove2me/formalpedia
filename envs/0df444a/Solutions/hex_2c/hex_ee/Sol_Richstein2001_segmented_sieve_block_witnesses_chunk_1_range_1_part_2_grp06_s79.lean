-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s79
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T22:50:24.368386+00:00
-- url     : https://prove2.me/submissions/2dfb90cb-3dac-463c-9ee8-aa4f2ca4cb32

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_54.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3901
import Theorems.hex_64.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3902
import Theorems.hex_ea.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3903
import Theorems.hex_56.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3904
import Theorems.hex_40.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3905
import Theorems.hex_a3.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3906
import Theorems.hex_73.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3907
import Theorems.hex_89.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3908
import Theorems.hex_15.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3909
import Theorems.hex_7a.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3910
import Theorems.hex_d0.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3911
import Theorems.hex_f0.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3912
import Theorems.hex_29.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3913
import Theorems.hex_2a.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3914
import Theorems.hex_2d.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3915
import Theorems.hex_2e.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3916
import Theorems.hex_00.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3917
import Theorems.hex_06.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3918
import Theorems.hex_17.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3919
import Theorems.hex_ac.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3920
import Theorems.hex_e6.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3921
import Theorems.hex_00.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3922
import Theorems.hex_f6.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3923
import Theorems.hex_d0.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3924
import Theorems.hex_6f.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3925
import Theorems.hex_98.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3926
import Theorems.hex_44.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3927
import Theorems.hex_8f.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3928
import Theorems.hex_b1.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3929
import Theorems.hex_29.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3930
import Theorems.hex_6e.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3931
import Theorems.hex_7d.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3932
import Theorems.hex_cc.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3933
import Theorems.hex_d0.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3934
import Theorems.hex_e9.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3935
import Theorems.hex_70.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3936
import Theorems.hex_59.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3937
import Theorems.hex_53.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3938
import Theorems.hex_1b.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3939
import Theorems.hex_d3.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3940
import Theorems.hex_2d.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3941
import Theorems.hex_d7.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3942
import Theorems.hex_37.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3943
import Theorems.hex_ee.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3944
import Theorems.hex_57.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3945
import Theorems.hex_77.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3946
import Theorems.hex_2e.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3947
import Theorems.hex_89.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3948
import Theorems.hex_d2.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3949
import Theorems.hex_8f.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s79` (blocks [51239000, 51239500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51239000 <= b) (hhi : b < 51239500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51239250 with h24 | h24
  · rcases Nat.lt_or_ge b 51239130 with h12 | h12
    · rcases Nat.lt_or_ge b 51239070 with h6 | h6
      · rcases Nat.lt_or_ge b 51239040 with h3 | h3
        · rcases Nat.lt_or_ge b 51239020 with h1 | h1
          · rcases Nat.lt_or_ge b 51239010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3901 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3902 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51239030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3903 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3904 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239060 with h5 | h5
          · rcases Nat.lt_or_ge b 51239050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3905 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3906 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3907 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51239100 with h9 | h9
        · rcases Nat.lt_or_ge b 51239090 with h8 | h8
          · rcases Nat.lt_or_ge b 51239080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3908 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3909 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3910 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239120 with h11 | h11
          · rcases Nat.lt_or_ge b 51239110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3911 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3912 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3913 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51239190 with h18 | h18
      · rcases Nat.lt_or_ge b 51239160 with h15 | h15
        · rcases Nat.lt_or_ge b 51239150 with h14 | h14
          · rcases Nat.lt_or_ge b 51239140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3914 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3915 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3916 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239180 with h17 | h17
          · rcases Nat.lt_or_ge b 51239170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3917 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3918 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3919 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51239220 with h21 | h21
        · rcases Nat.lt_or_ge b 51239210 with h20 | h20
          · rcases Nat.lt_or_ge b 51239200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3920 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3921 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3922 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239240 with h23 | h23
          · rcases Nat.lt_or_ge b 51239230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3923 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3924 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3925 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51239380 with h37 | h37
    · rcases Nat.lt_or_ge b 51239320 with h31 | h31
      · rcases Nat.lt_or_ge b 51239290 with h28 | h28
        · rcases Nat.lt_or_ge b 51239270 with h26 | h26
          · rcases Nat.lt_or_ge b 51239260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3926 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3927 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51239280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3928 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3929 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239310 with h30 | h30
          · rcases Nat.lt_or_ge b 51239300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3930 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3931 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3932 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51239350 with h34 | h34
        · rcases Nat.lt_or_ge b 51239340 with h33 | h33
          · rcases Nat.lt_or_ge b 51239330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3933 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3934 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3935 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239370 with h36 | h36
          · rcases Nat.lt_or_ge b 51239360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3936 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3937 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3938 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51239440 with h43 | h43
      · rcases Nat.lt_or_ge b 51239410 with h40 | h40
        · rcases Nat.lt_or_ge b 51239400 with h39 | h39
          · rcases Nat.lt_or_ge b 51239390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3939 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3940 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3941 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239430 with h42 | h42
          · rcases Nat.lt_or_ge b 51239420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3942 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3943 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3944 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51239470 with h46 | h46
        · rcases Nat.lt_or_ge b 51239460 with h45 | h45
          · rcases Nat.lt_or_ge b 51239450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3945 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3946 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3947 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51239490 with h48 | h48
          · rcases Nat.lt_or_ge b 51239480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3948 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3949 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3950 b hb (by omega) (by omega)
