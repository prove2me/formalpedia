-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s81
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-04T08:53:38.350195+00:00
-- url     : https://prove2.me/submissions/84bb6704-e0fc-40af-96a9-1a272d1ce069

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f5.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4001
import Theorems.hex_c2.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4002
import Theorems.hex_db.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4003
import Theorems.hex_a2.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4004
import Theorems.hex_48.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4005
import Theorems.hex_22.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4006
import Theorems.hex_e1.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4007
import Theorems.hex_d7.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4008
import Theorems.hex_01.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4009
import Theorems.hex_c3.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4010
import Theorems.hex_f8.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4011
import Theorems.hex_85.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4012
import Theorems.hex_25.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4013
import Theorems.hex_16.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4014
import Theorems.hex_58.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4015
import Theorems.hex_30.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4016
import Theorems.hex_1d.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4017
import Theorems.hex_7f.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4018
import Theorems.hex_81.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4019
import Theorems.hex_cb.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4020
import Theorems.hex_a8.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4021
import Theorems.hex_fe.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4022
import Theorems.hex_5c.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4023
import Theorems.hex_78.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4024
import Theorems.hex_d9.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4025
import Theorems.hex_2d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4026
import Theorems.hex_c1.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4027
import Theorems.hex_b7.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4028
import Theorems.hex_ee.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4029
import Theorems.hex_8e.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4030
import Theorems.hex_7c.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4031
import Theorems.hex_cd.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4032
import Theorems.hex_10.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4033
import Theorems.hex_6b.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4034
import Theorems.hex_59.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4035
import Theorems.hex_55.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4036
import Theorems.hex_e5.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4037
import Theorems.hex_df.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4038
import Theorems.hex_d1.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4039
import Theorems.hex_a7.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4040
import Theorems.hex_ce.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4041
import Theorems.hex_da.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4042
import Theorems.hex_ae.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4043
import Theorems.hex_ef.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4044
import Theorems.hex_30.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4045
import Theorems.hex_23.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4046
import Theorems.hex_64.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4047
import Theorems.hex_bf.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4048
import Theorems.hex_56.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4049
import Theorems.hex_80.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s81` (blocks [50446000, 50446500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50446000 <= b) (hhi : b < 50446500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50446250 with h24 | h24
  · rcases Nat.lt_or_ge b 50446130 with h12 | h12
    · rcases Nat.lt_or_ge b 50446070 with h6 | h6
      · rcases Nat.lt_or_ge b 50446040 with h3 | h3
        · rcases Nat.lt_or_ge b 50446020 with h1 | h1
          · rcases Nat.lt_or_ge b 50446010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50446030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446060 with h5 | h5
          · rcases Nat.lt_or_ge b 50446050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50446100 with h9 | h9
        · rcases Nat.lt_or_ge b 50446090 with h8 | h8
          · rcases Nat.lt_or_ge b 50446080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446120 with h11 | h11
          · rcases Nat.lt_or_ge b 50446110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50446190 with h18 | h18
      · rcases Nat.lt_or_ge b 50446160 with h15 | h15
        · rcases Nat.lt_or_ge b 50446150 with h14 | h14
          · rcases Nat.lt_or_ge b 50446140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446180 with h17 | h17
          · rcases Nat.lt_or_ge b 50446170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50446220 with h21 | h21
        · rcases Nat.lt_or_ge b 50446210 with h20 | h20
          · rcases Nat.lt_or_ge b 50446200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446240 with h23 | h23
          · rcases Nat.lt_or_ge b 50446230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50446380 with h37 | h37
    · rcases Nat.lt_or_ge b 50446320 with h31 | h31
      · rcases Nat.lt_or_ge b 50446290 with h28 | h28
        · rcases Nat.lt_or_ge b 50446270 with h26 | h26
          · rcases Nat.lt_or_ge b 50446260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50446280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446310 with h30 | h30
          · rcases Nat.lt_or_ge b 50446300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50446350 with h34 | h34
        · rcases Nat.lt_or_ge b 50446340 with h33 | h33
          · rcases Nat.lt_or_ge b 50446330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446370 with h36 | h36
          · rcases Nat.lt_or_ge b 50446360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50446440 with h43 | h43
      · rcases Nat.lt_or_ge b 50446410 with h40 | h40
        · rcases Nat.lt_or_ge b 50446400 with h39 | h39
          · rcases Nat.lt_or_ge b 50446390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446430 with h42 | h42
          · rcases Nat.lt_or_ge b 50446420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50446470 with h46 | h46
        · rcases Nat.lt_or_ge b 50446460 with h45 | h45
          · rcases Nat.lt_or_ge b 50446450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50446490 with h48 | h48
          · rcases Nat.lt_or_ge b 50446480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k4050 b hb (by omega) (by omega)
