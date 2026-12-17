-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:13:09.13527+00:00
-- url     : https://prove2.me/submissions/c0cbafd3-3c4d-4794-8ba5-508d769a6e74

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_52.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065375
import Theorems.hex_86.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065376
import Theorems.hex_d3.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065377
import Theorems.hex_8c.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065378
import Theorems.hex_8a.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065379
import Theorems.hex_6a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065380
import Theorems.hex_89.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065381
import Theorems.hex_29.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065382
import Theorems.hex_c3.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065383
import Theorems.hex_2f.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065384
import Theorems.hex_2e.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065385
import Theorems.hex_89.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065386
import Theorems.hex_47.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065387
import Theorems.hex_05.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065388
import Theorems.hex_74.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065389
import Theorems.hex_f9.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065390
import Theorems.hex_16.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065391
import Theorems.hex_a9.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065392
import Theorems.hex_2d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065393
import Theorems.hex_5a.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065394
import Theorems.hex_68.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065395
import Theorems.hex_cd.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065396
import Theorems.hex_d3.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065397
import Theorems.hex_a4.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065398
import Theorems.hex_5d.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55_b52065399

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065375 <= b) (hhi : b < 52065400) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065376
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065375 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065377
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065376 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065378
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065377 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065379
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065378 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065380
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065379 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065381
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065380 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065382
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065381 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065383
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065382 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065384
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065383 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065385
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065384 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065386
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065385 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065387
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065386 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065388
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065387 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065389
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065388 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065390
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065389 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065391
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065390 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065392
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065391 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065393
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065392 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065394
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065393 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065395
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065394 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065396
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065395 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065397
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065396 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065398
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065397 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065399
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065398 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065399 b hb (by omega) (by omega)
