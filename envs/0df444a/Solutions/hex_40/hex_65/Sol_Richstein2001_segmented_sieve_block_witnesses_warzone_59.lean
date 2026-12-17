-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:27:28.289864+00:00
-- url     : https://prove2.me/submissions/b5327abd-054f-402a-ad48-54f532467306

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_4d.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065475
import Theorems.hex_3d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065476
import Theorems.hex_f0.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065477
import Theorems.hex_33.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065478
import Theorems.hex_16.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065479
import Theorems.hex_ed.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065480
import Theorems.hex_a1.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065481
import Theorems.hex_9f.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065482
import Theorems.hex_79.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065483
import Theorems.hex_ab.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065484
import Theorems.hex_bb.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065485
import Theorems.hex_0c.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065486
import Theorems.hex_a0.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065487
import Theorems.hex_b9.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065488
import Theorems.hex_49.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065489
import Theorems.hex_70.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065490
import Theorems.hex_18.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065491
import Theorems.hex_6b.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065492
import Theorems.hex_64.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065493
import Theorems.hex_51.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065494
import Theorems.hex_3f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065495
import Theorems.hex_87.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065496
import Theorems.hex_80.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065497
import Theorems.hex_e4.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065498
import Theorems.hex_e7.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59_b52065499

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065475 <= b) (hhi : b < 52065500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065476
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065475 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065477
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065476 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065478
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065477 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065479
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065478 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065480
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065479 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065481
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065480 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065482
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065481 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065483
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065482 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065484
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065483 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065485
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065484 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065486
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065485 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065487
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065486 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065488
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065487 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065489
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065488 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065490
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065489 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065491
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065490 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065492
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065491 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065493
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065492 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065494
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065493 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065495
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065494 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065496
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065495 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065497
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065496 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065498
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065497 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065499
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065498 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065499 b hb (by omega) (by omega)
