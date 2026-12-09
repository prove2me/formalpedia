-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s01
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:10:26.260189+00:00
-- url     : https://prove2.me/submissions/33fa48ef-d307-4bba-9ba8-f4aa016e7073

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b6.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0001
import Theorems.hex_05.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0002
import Theorems.hex_62.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0003
import Theorems.hex_a2.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0004
import Theorems.hex_09.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0005
import Theorems.hex_a5.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0006
import Theorems.hex_9d.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0007
import Theorems.hex_93.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0008
import Theorems.hex_be.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0009
import Theorems.hex_b0.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0010
import Theorems.hex_bf.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0011
import Theorems.hex_e8.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0012
import Theorems.hex_02.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0013
import Theorems.hex_99.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0014
import Theorems.hex_47.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0015
import Theorems.hex_ad.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0016
import Theorems.hex_bb.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0017
import Theorems.hex_d8.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0018
import Theorems.hex_7d.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0019
import Theorems.hex_5c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0020
import Theorems.hex_d1.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0021
import Theorems.hex_f0.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0022
import Theorems.hex_c4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0023
import Theorems.hex_08.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0024
import Theorems.hex_0d.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0025
import Theorems.hex_d7.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0026
import Theorems.hex_cb.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0027
import Theorems.hex_f2.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0028
import Theorems.hex_91.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0029
import Theorems.hex_89.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0030
import Theorems.hex_8f.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0031
import Theorems.hex_9b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0032
import Theorems.hex_4e.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0033
import Theorems.hex_65.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0034
import Theorems.hex_dd.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0035
import Theorems.hex_af.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0036
import Theorems.hex_a3.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0037
import Theorems.hex_73.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0038
import Theorems.hex_bd.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0039
import Theorems.hex_c4.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0040
import Theorems.hex_08.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0041
import Theorems.hex_85.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0042
import Theorems.hex_39.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0043
import Theorems.hex_78.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0044
import Theorems.hex_23.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0045
import Theorems.hex_57.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0046
import Theorems.hex_ef.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0047
import Theorems.hex_ac.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0048
import Theorems.hex_d1.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0049
import Theorems.hex_86.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s01` (blocks [51040000, 51040500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51040000 <= b) (hhi : b < 51040500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51040250 with h24 | h24
  · rcases Nat.lt_or_ge b 51040130 with h12 | h12
    · rcases Nat.lt_or_ge b 51040070 with h6 | h6
      · rcases Nat.lt_or_ge b 51040040 with h3 | h3
        · rcases Nat.lt_or_ge b 51040020 with h1 | h1
          · rcases Nat.lt_or_ge b 51040010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51040030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040060 with h5 | h5
          · rcases Nat.lt_or_ge b 51040050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51040100 with h9 | h9
        · rcases Nat.lt_or_ge b 51040090 with h8 | h8
          · rcases Nat.lt_or_ge b 51040080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040120 with h11 | h11
          · rcases Nat.lt_or_ge b 51040110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51040190 with h18 | h18
      · rcases Nat.lt_or_ge b 51040160 with h15 | h15
        · rcases Nat.lt_or_ge b 51040150 with h14 | h14
          · rcases Nat.lt_or_ge b 51040140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040180 with h17 | h17
          · rcases Nat.lt_or_ge b 51040170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51040220 with h21 | h21
        · rcases Nat.lt_or_ge b 51040210 with h20 | h20
          · rcases Nat.lt_or_ge b 51040200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040240 with h23 | h23
          · rcases Nat.lt_or_ge b 51040230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51040380 with h37 | h37
    · rcases Nat.lt_or_ge b 51040320 with h31 | h31
      · rcases Nat.lt_or_ge b 51040290 with h28 | h28
        · rcases Nat.lt_or_ge b 51040270 with h26 | h26
          · rcases Nat.lt_or_ge b 51040260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51040280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040310 with h30 | h30
          · rcases Nat.lt_or_ge b 51040300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51040350 with h34 | h34
        · rcases Nat.lt_or_ge b 51040340 with h33 | h33
          · rcases Nat.lt_or_ge b 51040330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040370 with h36 | h36
          · rcases Nat.lt_or_ge b 51040360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51040440 with h43 | h43
      · rcases Nat.lt_or_ge b 51040410 with h40 | h40
        · rcases Nat.lt_or_ge b 51040400 with h39 | h39
          · rcases Nat.lt_or_ge b 51040390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040430 with h42 | h42
          · rcases Nat.lt_or_ge b 51040420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51040470 with h46 | h46
        · rcases Nat.lt_or_ge b 51040460 with h45 | h45
          · rcases Nat.lt_or_ge b 51040450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51040490 with h48 | h48
          · rcases Nat.lt_or_ge b 51040480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k0050 b hb (by omega) (by omega)
