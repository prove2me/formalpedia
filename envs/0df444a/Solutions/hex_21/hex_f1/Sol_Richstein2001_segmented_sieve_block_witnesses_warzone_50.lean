-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:52.4009+00:00
-- url     : https://prove2.me/submissions/77b1329b-8ac9-488c-93e3-bb3c7040f14c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_fb.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065250
import Theorems.hex_04.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065251
import Theorems.hex_f3.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065252
import Theorems.hex_9e.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065253
import Theorems.hex_11.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065254
import Theorems.hex_0f.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065255
import Theorems.hex_21.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065256
import Theorems.hex_a2.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065257
import Theorems.hex_d8.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065258
import Theorems.hex_44.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065259
import Theorems.hex_7c.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065260
import Theorems.hex_a7.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065261
import Theorems.hex_dc.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065262
import Theorems.hex_66.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065263
import Theorems.hex_4f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065264
import Theorems.hex_55.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065265
import Theorems.hex_15.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065266
import Theorems.hex_a1.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065267
import Theorems.hex_4d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065268
import Theorems.hex_43.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065269
import Theorems.hex_60.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065270
import Theorems.hex_ee.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065271
import Theorems.hex_63.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065272
import Theorems.hex_d4.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065273
import Theorems.hex_17.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50_b52065274

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065250 <= b) (hhi : b < 52065275) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065251
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065250 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065252
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065251 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065253
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065252 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065254
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065253 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065255
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065254 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065256
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065255 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065257
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065256 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065258
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065257 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065259
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065258 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065260
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065259 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065261
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065260 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065262
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065261 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065263
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065262 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065264
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065263 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065265
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065264 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065266
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065265 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065267
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065266 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065268
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065267 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065269
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065268 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065270
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065269 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065271
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065270 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065272
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065271 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065273
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065272 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065274
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065273 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065274 b hb (by omega) (by omega)
