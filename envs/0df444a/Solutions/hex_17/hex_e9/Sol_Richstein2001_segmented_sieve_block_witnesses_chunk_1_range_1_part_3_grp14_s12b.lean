-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s12b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T20:35:05.957197+00:00
-- url     : https://prove2.me/submissions/d3311002-2bef-4e53-8a6a-52334887da77

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_6c.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0276b
import Theorems.hex_c6.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0277b
import Theorems.hex_3e.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0278b
import Theorems.hex_5a.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0279b
import Theorems.hex_ce.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0280b
import Theorems.hex_3d.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0281b
import Theorems.hex_37.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0282b
import Theorems.hex_f2.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0283b
import Theorems.hex_33.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0284b
import Theorems.hex_3d.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0285b
import Theorems.hex_6c.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0286b
import Theorems.hex_14.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0287b
import Theorems.hex_d8.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0288b
import Theorems.hex_75.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0289b
import Theorems.hex_22.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0290b
import Theorems.hex_d0.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0291b
import Theorems.hex_8d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0292b
import Theorems.hex_4f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0293b
import Theorems.hex_3b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0294b
import Theorems.hex_ac.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0295b
import Theorems.hex_a5.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0296b
import Theorems.hex_f8.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0297b
import Theorems.hex_29.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0298b
import Theorems.hex_eb.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0299b
import Theorems.hex_b1.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0300b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52525500 <= b) (hhi : b < 52526000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52525520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0276b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52525540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0277b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52525560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0278b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52525580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0279b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52525600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0280b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52525620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0281b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52525640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0282b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52525660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0283b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52525680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0284b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52525700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0285b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52525720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0286b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52525740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0287b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52525760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0288b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52525780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0289b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52525800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0290b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52525820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0291b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52525840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0292b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52525860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0293b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52525880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0294b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52525900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0295b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52525920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0296b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52525940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0297b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52525960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0298b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52525980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0299b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0300b b hb (by omega) (by omega)
