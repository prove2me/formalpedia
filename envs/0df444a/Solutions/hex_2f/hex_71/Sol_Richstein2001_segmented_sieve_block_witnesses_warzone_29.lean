-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:04:23.768985+00:00
-- url     : https://prove2.me/submissions/25a483a8-5caf-4d18-8a52-2dc543014fa5

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_24.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999725
import Theorems.hex_ee.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999726
import Theorems.hex_51.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999727
import Theorems.hex_1b.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999728
import Theorems.hex_31.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999729
import Theorems.hex_9b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999730
import Theorems.hex_e0.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999731
import Theorems.hex_91.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999732
import Theorems.hex_71.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999733
import Theorems.hex_df.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999734
import Theorems.hex_8a.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999735
import Theorems.hex_3d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999736
import Theorems.hex_9c.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999737
import Theorems.hex_8e.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999738
import Theorems.hex_10.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999739
import Theorems.hex_fe.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999740
import Theorems.hex_ac.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999741
import Theorems.hex_28.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999742
import Theorems.hex_d0.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999743
import Theorems.hex_b1.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999744
import Theorems.hex_2e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999745
import Theorems.hex_8b.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999746
import Theorems.hex_f3.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999747
import Theorems.hex_84.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999748
import Theorems.hex_b0.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29_b52999749

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999725 <= b) (hhi : b < 52999750) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999726
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999725 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999727
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999726 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999728
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999727 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999729
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999728 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999730
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999729 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999731
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999730 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999732
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999731 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999733
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999732 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999734
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999733 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999735
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999734 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999736
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999735 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999737
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999736 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999738
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999737 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999739
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999738 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999740
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999739 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999741
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999740 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999742
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999741 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999743
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999742 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999744
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999743 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999745
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999744 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999746
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999745 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999747
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999746 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999748
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999747 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999749
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999748 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999749 b hb (by omega) (by omega)
