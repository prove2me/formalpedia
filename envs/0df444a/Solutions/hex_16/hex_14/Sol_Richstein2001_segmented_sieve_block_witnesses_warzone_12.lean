-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_12
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:17.538068+00:00
-- url     : https://prove2.me/submissions/6df759d3-2567-42b0-8999-d50d70453ad0

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_4a.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999300
import Theorems.hex_0c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999301
import Theorems.hex_17.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999302
import Theorems.hex_ee.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999303
import Theorems.hex_9d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999304
import Theorems.hex_63.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999305
import Theorems.hex_f4.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999306
import Theorems.hex_a5.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999307
import Theorems.hex_e9.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999308
import Theorems.hex_b6.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999309
import Theorems.hex_99.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999310
import Theorems.hex_50.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999311
import Theorems.hex_29.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999312
import Theorems.hex_91.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999313
import Theorems.hex_4d.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999314
import Theorems.hex_e2.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999315
import Theorems.hex_35.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999316
import Theorems.hex_98.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999317
import Theorems.hex_e2.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999318
import Theorems.hex_7e.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999319
import Theorems.hex_1a.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999320
import Theorems.hex_c4.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999321
import Theorems.hex_79.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999322
import Theorems.hex_8a.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999323
import Theorems.hex_de.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999324

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999300 <= b) (hhi : b < 52999325) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999301
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999300 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999302
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999301 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999303
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999302 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999304
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999303 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999305
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999304 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999306
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999305 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999307
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999306 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999308
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999307 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999309
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999308 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999310
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999309 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999311
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999310 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999312
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999311 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999313
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999312 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999314
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999313 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999315
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999314 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999316
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999315 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999317
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999316 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999318
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999317 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999319
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999318 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999320
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999319 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999321
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999320 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999322
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999321 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999323
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999322 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999324
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999323 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999324 b hb (by omega) (by omega)
