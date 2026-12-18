-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T10:09:08.005112+00:00
-- url     : https://prove2.me/submissions/0634ea20-26a3-42b1-aee6-d98745fde4c2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_87.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s01
import Theorems.hex_82.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s02
import Theorems.hex_ac.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s03
import Theorems.hex_4d.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s04
import Theorems.hex_af.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s05
import Theorems.hex_55.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s06
import Theorems.hex_37.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s07
import Theorems.hex_29.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s08
import Theorems.hex_da.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s09
import Theorems.hex_0f.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s10
import Theorems.hex_dc.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s11
import Theorems.hex_7c.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s12
import Theorems.hex_5f.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s13
import Theorems.hex_64.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s14
import Theorems.hex_9e.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s15
import Theorems.hex_39.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s16
import Theorems.hex_86.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s17
import Theorems.hex_25.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s18
import Theorems.hex_c6.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s19
import Theorems.hex_c4.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s20
import Theorems.hex_4a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s21
import Theorems.hex_ee.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s22
import Theorems.hex_0d.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s23
import Theorems.hex_ce.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s24
import Theorems.hex_f9.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s25
import Theorems.hex_e8.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s26
import Theorems.hex_3b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s27
import Theorems.hex_95.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s28
import Theorems.hex_f4.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s29
import Theorems.hex_31.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s30
import Theorems.hex_af.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s31
import Theorems.hex_b6.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s32
import Theorems.hex_a8.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s33
import Theorems.hex_03.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s34
import Theorems.hex_0c.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s35
import Theorems.hex_f4.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s36
import Theorems.hex_b9.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s37
import Theorems.hex_88.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s38
import Theorems.hex_87.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s39
import Theorems.hex_69.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s40
import Theorems.hex_7e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s41
import Theorems.hex_7b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s42
import Theorems.hex_5f.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s43
import Theorems.hex_f6.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s44
import Theorems.hex_04.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s45
import Theorems.hex_11.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s46
import Theorems.hex_2f.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s47
import Theorems.hex_af.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s48
import Theorems.hex_13.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s49
import Theorems.hex_4e.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s50
import Theorems.hex_b9.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s51
import Theorems.hex_f3.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s52
import Theorems.hex_4f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s53
import Theorems.hex_91.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s54
import Theorems.hex_2b.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s55
import Theorems.hex_26.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s56
import Theorems.hex_8c.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s57
import Theorems.hex_71.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s58
import Theorems.hex_91.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s59
import Theorems.hex_bb.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s60
import Theorems.hex_cf.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s61
import Theorems.hex_75.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s62
import Theorems.hex_fe.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s63
import Theorems.hex_0c.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s64
import Theorems.hex_b5.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s65
import Theorems.hex_cf.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s66
import Theorems.hex_13.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s67
import Theorems.hex_0a.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s68
import Theorems.hex_de.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s69
import Theorems.hex_02.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s70
import Theorems.hex_61.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s71
import Theorems.hex_33.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s72
import Theorems.hex_7e.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s73
import Theorems.hex_61.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s74
import Theorems.hex_eb.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s75
import Theorems.hex_02.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s76
import Theorems.hex_7b.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s77
import Theorems.hex_63.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s78
import Theorems.hex_fa.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s79
import Theorems.hex_a0.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13` (blocks [52480000, 52520000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52480000 <= b) (hhi : b < 52520000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52500000 with h39 | h39
  · rcases Nat.lt_or_ge b 52490000 with h19 | h19
    · rcases Nat.lt_or_ge b 52485000 with h9 | h9
      · rcases Nat.lt_or_ge b 52482500 with h4 | h4
        · rcases Nat.lt_or_ge b 52481500 with h2 | h2
          · rcases Nat.lt_or_ge b 52481000 with h1 | h1
            · rcases Nat.lt_or_ge b 52480500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52482000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52484000 with h7 | h7
          · rcases Nat.lt_or_ge b 52483500 with h6 | h6
            · rcases Nat.lt_or_ge b 52483000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52484500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52487500 with h14 | h14
        · rcases Nat.lt_or_ge b 52486500 with h12 | h12
          · rcases Nat.lt_or_ge b 52486000 with h11 | h11
            · rcases Nat.lt_or_ge b 52485500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52487000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52489000 with h17 | h17
          · rcases Nat.lt_or_ge b 52488500 with h16 | h16
            · rcases Nat.lt_or_ge b 52488000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52489500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52495000 with h29 | h29
      · rcases Nat.lt_or_ge b 52492500 with h24 | h24
        · rcases Nat.lt_or_ge b 52491500 with h22 | h22
          · rcases Nat.lt_or_ge b 52491000 with h21 | h21
            · rcases Nat.lt_or_ge b 52490500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52492000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52494000 with h27 | h27
          · rcases Nat.lt_or_ge b 52493500 with h26 | h26
            · rcases Nat.lt_or_ge b 52493000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52494500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52497500 with h34 | h34
        · rcases Nat.lt_or_ge b 52496500 with h32 | h32
          · rcases Nat.lt_or_ge b 52496000 with h31 | h31
            · rcases Nat.lt_or_ge b 52495500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52497000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52499000 with h37 | h37
          · rcases Nat.lt_or_ge b 52498500 with h36 | h36
            · rcases Nat.lt_or_ge b 52498000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52499500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52510000 with h59 | h59
    · rcases Nat.lt_or_ge b 52505000 with h49 | h49
      · rcases Nat.lt_or_ge b 52502500 with h44 | h44
        · rcases Nat.lt_or_ge b 52501500 with h42 | h42
          · rcases Nat.lt_or_ge b 52501000 with h41 | h41
            · rcases Nat.lt_or_ge b 52500500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52502000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52504000 with h47 | h47
          · rcases Nat.lt_or_ge b 52503500 with h46 | h46
            · rcases Nat.lt_or_ge b 52503000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52504500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52507500 with h54 | h54
        · rcases Nat.lt_or_ge b 52506500 with h52 | h52
          · rcases Nat.lt_or_ge b 52506000 with h51 | h51
            · rcases Nat.lt_or_ge b 52505500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52507000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52509000 with h57 | h57
          · rcases Nat.lt_or_ge b 52508500 with h56 | h56
            · rcases Nat.lt_or_ge b 52508000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52509500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52515000 with h69 | h69
      · rcases Nat.lt_or_ge b 52512500 with h64 | h64
        · rcases Nat.lt_or_ge b 52511500 with h62 | h62
          · rcases Nat.lt_or_ge b 52511000 with h61 | h61
            · rcases Nat.lt_or_ge b 52510500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52512000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52514000 with h67 | h67
          · rcases Nat.lt_or_ge b 52513500 with h66 | h66
            · rcases Nat.lt_or_ge b 52513000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52514500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52517500 with h74 | h74
        · rcases Nat.lt_or_ge b 52516500 with h72 | h72
          · rcases Nat.lt_or_ge b 52516000 with h71 | h71
            · rcases Nat.lt_or_ge b 52515500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52517000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52519000 with h77 | h77
          · rcases Nat.lt_or_ge b 52518500 with h76 | h76
            · rcases Nat.lt_or_ge b 52518000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52519500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s80 b hb (by omega) (by omega)
