-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:02:42.276907+00:00
-- url     : https://prove2.me/submissions/5d4a438c-b481-405a-ab33-941a57735919

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_68.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065325
import Theorems.hex_eb.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065326
import Theorems.hex_c9.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065327
import Theorems.hex_eb.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065328
import Theorems.hex_a2.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065329
import Theorems.hex_31.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065330
import Theorems.hex_2a.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065331
import Theorems.hex_38.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065332
import Theorems.hex_9c.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065333
import Theorems.hex_91.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065334
import Theorems.hex_44.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065335
import Theorems.hex_b2.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065336
import Theorems.hex_4d.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065337
import Theorems.hex_49.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065338
import Theorems.hex_10.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065339
import Theorems.hex_17.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065340
import Theorems.hex_a6.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065341
import Theorems.hex_4d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065342
import Theorems.hex_d1.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065343
import Theorems.hex_f0.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065344
import Theorems.hex_de.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065345
import Theorems.hex_60.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065346
import Theorems.hex_9c.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065347
import Theorems.hex_84.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065348
import Theorems.hex_5e.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53_b52065349

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065325 <= b) (hhi : b < 52065350) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065326
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065325 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065327
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065326 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065328
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065327 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065329
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065328 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065330
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065329 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065331
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065330 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065332
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065331 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065333
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065332 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065334
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065333 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065335
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065334 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065336
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065335 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065337
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065336 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065338
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065337 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065339
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065338 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065340
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065339 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065341
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065340 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065342
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065341 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065343
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065342 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065344
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065343 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065345
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065344 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065346
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065345 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065347
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065346 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065348
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065347 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065349
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065348 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065349 b hb (by omega) (by omega)
