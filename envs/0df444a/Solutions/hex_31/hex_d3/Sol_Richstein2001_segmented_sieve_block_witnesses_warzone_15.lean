-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_15
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:04:57.648486+00:00
-- url     : https://prove2.me/submissions/e28f98ca-6804-4c81-ae7b-666fb67d6510

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_02.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999375
import Theorems.hex_35.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999376
import Theorems.hex_8d.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999377
import Theorems.hex_ab.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999378
import Theorems.hex_86.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999379
import Theorems.hex_e6.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999380
import Theorems.hex_37.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999381
import Theorems.hex_e6.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999382
import Theorems.hex_d3.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999383
import Theorems.hex_7d.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999384
import Theorems.hex_96.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999385
import Theorems.hex_98.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999386
import Theorems.hex_20.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999387
import Theorems.hex_f0.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999388
import Theorems.hex_ba.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999389
import Theorems.hex_d3.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999390
import Theorems.hex_1f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999391
import Theorems.hex_b8.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999392
import Theorems.hex_e2.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999393
import Theorems.hex_0b.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999394
import Theorems.hex_f5.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999395
import Theorems.hex_87.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999396
import Theorems.hex_8a.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999397
import Theorems.hex_e3.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999398
import Theorems.hex_f4.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999399

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999375 <= b) (hhi : b < 52999400) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999376
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999375 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999377
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999376 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999378
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999377 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999379
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999378 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999380
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999379 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999381
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999380 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999382
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999381 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999383
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999382 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999384
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999383 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999385
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999384 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999386
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999385 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999387
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999386 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999388
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999387 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999389
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999388 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999390
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999389 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999391
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999390 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999392
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999391 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999393
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999392 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999394
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999393 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999395
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999394 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999396
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999395 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999397
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999396 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999398
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999397 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999399
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999398 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999399 b hb (by omega) (by omega)
