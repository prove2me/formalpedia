-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s79
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T14:45:40.110374+00:00
-- url     : https://prove2.me/submissions/1ada7705-2f86-4350-9e25-de8723085f46
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a5.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_0
import Theorems.hex_37.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_1
import Theorems.hex_1f.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_2
import Theorems.hex_ea.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_3
import Theorems.hex_0f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_4
import Theorems.hex_af.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_5
import Theorems.hex_ca.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_6
import Theorems.hex_dd.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_7
import Theorems.hex_ab.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_8
import Theorems.hex_d1.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_9
import Theorems.hex_59.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_10
import Theorems.hex_6b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_11
import Theorems.hex_16.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_12
import Theorems.hex_c0.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_13
import Theorems.hex_5b.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_14
import Theorems.hex_31.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_15
import Theorems.hex_16.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_16
import Theorems.hex_3d.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_17
import Theorems.hex_a1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_18
import Theorems.hex_f8.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_19

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999000 <= b) (hhi : b < 52999500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999025
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_0 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999050
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_1 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999075
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_2 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999100
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_3 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999125
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_4 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999150
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_5 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999175
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_6 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999200
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_7 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999225
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_8 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999250
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_9 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999275
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_10 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999300
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_11 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999325
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_12 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999350
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_13 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999375
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_14 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999400
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_15 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999425
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_16 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999450
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_17 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999475
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_18 b hb (by omega) hk18
                                      ·
                                        exact Richstein2001.segmented_sieve_block_witnesses_warzone_19 b hb (by omega) (by omega)
