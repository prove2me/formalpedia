-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_16
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:28.717984+00:00
-- url     : https://prove2.me/submissions/3ac194d7-2a80-4755-95ae-f36e51273faf

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_eb.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999400
import Theorems.hex_4e.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999401
import Theorems.hex_ba.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999402
import Theorems.hex_48.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999403
import Theorems.hex_94.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999404
import Theorems.hex_52.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999405
import Theorems.hex_eb.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999406
import Theorems.hex_1b.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999407
import Theorems.hex_de.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999408
import Theorems.hex_3f.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999409
import Theorems.hex_ae.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999410
import Theorems.hex_b3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999411
import Theorems.hex_05.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999412
import Theorems.hex_a6.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999413
import Theorems.hex_15.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999414
import Theorems.hex_c7.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999415
import Theorems.hex_89.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999416
import Theorems.hex_51.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999417
import Theorems.hex_fb.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999418
import Theorems.hex_62.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999419
import Theorems.hex_78.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999420
import Theorems.hex_e9.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999421
import Theorems.hex_cc.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999422
import Theorems.hex_88.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999423
import Theorems.hex_bc.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999424

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999400 <= b) (hhi : b < 52999425) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999401
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999400 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999402
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999401 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999403
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999402 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999404
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999403 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999405
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999404 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999406
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999405 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999407
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999406 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999408
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999407 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999409
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999408 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999410
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999409 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999411
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999410 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999412
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999411 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999413
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999412 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999414
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999413 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999415
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999414 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999416
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999415 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999417
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999416 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999418
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999417 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999419
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999418 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999420
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999419 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999421
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999420 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999422
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999421 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999423
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999422 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999424
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999423 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999424 b hb (by omega) (by omega)
