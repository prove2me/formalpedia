-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:51.125486+00:00
-- url     : https://prove2.me/submissions/b6fe01f0-45ad-42aa-82ac-72338225b0a0

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_f5.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065200
import Theorems.hex_b0.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065201
import Theorems.hex_26.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065202
import Theorems.hex_39.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065203
import Theorems.hex_e5.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065204
import Theorems.hex_1f.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065205
import Theorems.hex_b4.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065206
import Theorems.hex_51.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065207
import Theorems.hex_03.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065208
import Theorems.hex_db.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065209
import Theorems.hex_32.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065210
import Theorems.hex_02.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065211
import Theorems.hex_4e.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065212
import Theorems.hex_76.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065213
import Theorems.hex_95.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065214
import Theorems.hex_be.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065215
import Theorems.hex_02.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065216
import Theorems.hex_75.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065217
import Theorems.hex_78.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065218
import Theorems.hex_ef.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065219
import Theorems.hex_de.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065220
import Theorems.hex_3d.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065221
import Theorems.hex_ef.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065222
import Theorems.hex_9a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065223
import Theorems.hex_1e.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48_b52065224

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065200 <= b) (hhi : b < 52065225) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065201
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065200 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065202
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065201 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065203
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065202 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065204
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065203 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065205
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065204 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065206
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065205 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065207
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065206 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065208
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065207 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065209
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065208 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065210
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065209 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065211
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065210 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065212
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065211 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065213
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065212 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065214
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065213 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065215
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065214 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065216
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065215 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065217
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065216 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065218
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065217 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065219
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065218 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065220
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065219 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065221
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065220 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065222
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065221 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065223
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065222 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065224
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065223 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065224 b hb (by omega) (by omega)
