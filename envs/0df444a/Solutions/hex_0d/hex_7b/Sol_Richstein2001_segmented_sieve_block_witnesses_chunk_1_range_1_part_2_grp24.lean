-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T01:03:17.577744+00:00
-- url     : https://prove2.me/submissions/04f57b6d-e371-46b8-9505-4efe2821ca51
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b6.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s01
import Theorems.hex_26.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s02
import Theorems.hex_af.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s03
import Theorems.hex_f8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s04
import Theorems.hex_0f.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s05
import Theorems.hex_6c.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s06
import Theorems.hex_5d.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s07
import Theorems.hex_04.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s08
import Theorems.hex_c0.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s09
import Theorems.hex_b1.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s10
import Theorems.hex_0a.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s11
import Theorems.hex_37.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s12
import Theorems.hex_0b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s13
import Theorems.hex_f0.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s14
import Theorems.hex_9e.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s15
import Theorems.hex_5a.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s16
import Theorems.hex_e3.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s17
import Theorems.hex_42.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s18
import Theorems.hex_4f.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s19
import Theorems.hex_43.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s20
import Theorems.hex_fe.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s21
import Theorems.hex_45.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s22
import Theorems.hex_ff.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s23
import Theorems.hex_de.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s24
import Theorems.hex_a3.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s25
import Theorems.hex_54.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s26
import Theorems.hex_93.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s27
import Theorems.hex_1d.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s28
import Theorems.hex_d7.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s29
import Theorems.hex_b4.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s30
import Theorems.hex_82.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s31
import Theorems.hex_2b.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s32
import Theorems.hex_21.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s33
import Theorems.hex_8a.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s34
import Theorems.hex_c0.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s35
import Theorems.hex_98.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s36
import Theorems.hex_5b.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s37
import Theorems.hex_f6.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s38
import Theorems.hex_78.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s39
import Theorems.hex_1a.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s40
import Theorems.hex_e4.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s41
import Theorems.hex_8f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s42
import Theorems.hex_cf.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s43
import Theorems.hex_b6.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s44
import Theorems.hex_9b.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s45
import Theorems.hex_b8.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s46
import Theorems.hex_35.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s47
import Theorems.hex_8d.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s48
import Theorems.hex_4b.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s49
import Theorems.hex_50.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s50
import Theorems.hex_f4.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s51
import Theorems.hex_a3.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s52
import Theorems.hex_6f.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s53
import Theorems.hex_a8.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s54
import Theorems.hex_69.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s55
import Theorems.hex_28.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s56
import Theorems.hex_1d.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s57
import Theorems.hex_55.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s58
import Theorems.hex_ec.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s59
import Theorems.hex_e6.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s60
import Theorems.hex_28.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s61
import Theorems.hex_b6.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s62
import Theorems.hex_09.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s63
import Theorems.hex_f4.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s64
import Theorems.hex_11.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s65
import Theorems.hex_85.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s66
import Theorems.hex_5a.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s67
import Theorems.hex_50.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s68
import Theorems.hex_bd.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s69
import Theorems.hex_b9.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s70
import Theorems.hex_27.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s71
import Theorems.hex_a6.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s72
import Theorems.hex_56.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s73
import Theorems.hex_49.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s74
import Theorems.hex_31.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s75
import Theorems.hex_3a.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s76
import Theorems.hex_5f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s77
import Theorems.hex_8d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s78
import Theorems.hex_ef.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s79
import Theorems.hex_18.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24` (blocks [51920000, 51960000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51920000 <= b) (hhi : b < 51960000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51940000 with h39 | h39
  · rcases Nat.lt_or_ge b 51930000 with h19 | h19
    · rcases Nat.lt_or_ge b 51925000 with h9 | h9
      · rcases Nat.lt_or_ge b 51922500 with h4 | h4
        · rcases Nat.lt_or_ge b 51921500 with h2 | h2
          · rcases Nat.lt_or_ge b 51921000 with h1 | h1
            · rcases Nat.lt_or_ge b 51920500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51922000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51924000 with h7 | h7
          · rcases Nat.lt_or_ge b 51923500 with h6 | h6
            · rcases Nat.lt_or_ge b 51923000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51924500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51927500 with h14 | h14
        · rcases Nat.lt_or_ge b 51926500 with h12 | h12
          · rcases Nat.lt_or_ge b 51926000 with h11 | h11
            · rcases Nat.lt_or_ge b 51925500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51927000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51929000 with h17 | h17
          · rcases Nat.lt_or_ge b 51928500 with h16 | h16
            · rcases Nat.lt_or_ge b 51928000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51929500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51935000 with h29 | h29
      · rcases Nat.lt_or_ge b 51932500 with h24 | h24
        · rcases Nat.lt_or_ge b 51931500 with h22 | h22
          · rcases Nat.lt_or_ge b 51931000 with h21 | h21
            · rcases Nat.lt_or_ge b 51930500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51932000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51934000 with h27 | h27
          · rcases Nat.lt_or_ge b 51933500 with h26 | h26
            · rcases Nat.lt_or_ge b 51933000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51934500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51937500 with h34 | h34
        · rcases Nat.lt_or_ge b 51936500 with h32 | h32
          · rcases Nat.lt_or_ge b 51936000 with h31 | h31
            · rcases Nat.lt_or_ge b 51935500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51937000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51939000 with h37 | h37
          · rcases Nat.lt_or_ge b 51938500 with h36 | h36
            · rcases Nat.lt_or_ge b 51938000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51939500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51950000 with h59 | h59
    · rcases Nat.lt_or_ge b 51945000 with h49 | h49
      · rcases Nat.lt_or_ge b 51942500 with h44 | h44
        · rcases Nat.lt_or_ge b 51941500 with h42 | h42
          · rcases Nat.lt_or_ge b 51941000 with h41 | h41
            · rcases Nat.lt_or_ge b 51940500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51942000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51944000 with h47 | h47
          · rcases Nat.lt_or_ge b 51943500 with h46 | h46
            · rcases Nat.lt_or_ge b 51943000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51944500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51947500 with h54 | h54
        · rcases Nat.lt_or_ge b 51946500 with h52 | h52
          · rcases Nat.lt_or_ge b 51946000 with h51 | h51
            · rcases Nat.lt_or_ge b 51945500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51947000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51949000 with h57 | h57
          · rcases Nat.lt_or_ge b 51948500 with h56 | h56
            · rcases Nat.lt_or_ge b 51948000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51949500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51955000 with h69 | h69
      · rcases Nat.lt_or_ge b 51952500 with h64 | h64
        · rcases Nat.lt_or_ge b 51951500 with h62 | h62
          · rcases Nat.lt_or_ge b 51951000 with h61 | h61
            · rcases Nat.lt_or_ge b 51950500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51952000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51954000 with h67 | h67
          · rcases Nat.lt_or_ge b 51953500 with h66 | h66
            · rcases Nat.lt_or_ge b 51953000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51954500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51957500 with h74 | h74
        · rcases Nat.lt_or_ge b 51956500 with h72 | h72
          · rcases Nat.lt_or_ge b 51956000 with h71 | h71
            · rcases Nat.lt_or_ge b 51955500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51957000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51959000 with h77 | h77
          · rcases Nat.lt_or_ge b 51958500 with h76 | h76
            · rcases Nat.lt_or_ge b 51958000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51959500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s80 b hb (by omega) (by omega)
