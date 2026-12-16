-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_17
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:03.000485+00:00
-- url     : https://prove2.me/submissions/90397a0e-1992-4219-b625-4aa0193cd887

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a4.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999425
import Theorems.hex_de.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999426
import Theorems.hex_47.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999427
import Theorems.hex_60.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999428
import Theorems.hex_56.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999429
import Theorems.hex_ef.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999430
import Theorems.hex_c1.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999431
import Theorems.hex_a3.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999432
import Theorems.hex_ee.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999433
import Theorems.hex_ce.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999434
import Theorems.hex_03.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999435
import Theorems.hex_bf.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999436
import Theorems.hex_db.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999437
import Theorems.hex_d1.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999438
import Theorems.hex_6a.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999439
import Theorems.hex_01.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999440
import Theorems.hex_c4.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999441
import Theorems.hex_ca.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999442
import Theorems.hex_dd.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999443
import Theorems.hex_4d.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999444
import Theorems.hex_02.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999445
import Theorems.hex_86.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999446
import Theorems.hex_3a.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999447
import Theorems.hex_06.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999448
import Theorems.hex_e7.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999449

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999425 <= b) (hhi : b < 52999450) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999426
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999425 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999427
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999426 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999428
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999427 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999429
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999428 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999430
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999429 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999431
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999430 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999432
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999431 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999433
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999432 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999434
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999433 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999435
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999434 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999436
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999435 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999437
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999436 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999438
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999437 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999439
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999438 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999440
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999439 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999441
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999440 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999442
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999441 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999443
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999442 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999444
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999443 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999445
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999444 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999446
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999445 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999447
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999446 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999448
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999447 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999449
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999448 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999449 b hb (by omega) (by omega)
