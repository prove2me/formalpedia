-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:44.027632+00:00
-- url     : https://prove2.me/submissions/43b420ac-4f0c-4225-8960-14762f69a827

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_0e.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999625
import Theorems.hex_81.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999626
import Theorems.hex_06.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999627
import Theorems.hex_d7.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999628
import Theorems.hex_f3.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999629
import Theorems.hex_de.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999630
import Theorems.hex_05.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999631
import Theorems.hex_9c.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999632
import Theorems.hex_0a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999633
import Theorems.hex_74.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999634
import Theorems.hex_6c.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999635
import Theorems.hex_de.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999636
import Theorems.hex_e9.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999637
import Theorems.hex_97.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999638
import Theorems.hex_2d.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999639
import Theorems.hex_a9.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999640
import Theorems.hex_37.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999641
import Theorems.hex_10.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999642
import Theorems.hex_42.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999643
import Theorems.hex_eb.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999644
import Theorems.hex_38.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999645
import Theorems.hex_1a.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999646
import Theorems.hex_49.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999647
import Theorems.hex_6f.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999648
import Theorems.hex_5d.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25_b52999649

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999625 <= b) (hhi : b < 52999650) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999626
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999625 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999627
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999626 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999628
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999627 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999629
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999628 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999630
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999629 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999631
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999630 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999632
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999631 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999633
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999632 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999634
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999633 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999635
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999634 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999636
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999635 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999637
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999636 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999638
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999637 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999639
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999638 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999640
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999639 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999641
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999640 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999642
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999641 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999643
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999642 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999644
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999643 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999645
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999644 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999646
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999645 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999647
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999646 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999648
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999647 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999649
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999648 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999649 b hb (by omega) (by omega)
