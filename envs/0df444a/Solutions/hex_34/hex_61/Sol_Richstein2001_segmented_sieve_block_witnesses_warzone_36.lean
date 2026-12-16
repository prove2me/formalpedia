-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:25:02.200575+00:00
-- url     : https://prove2.me/submissions/b7a7a084-a765-4537-966e-a42f8bcbef29

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_08.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999900
import Theorems.hex_ba.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999901
import Theorems.hex_77.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999902
import Theorems.hex_24.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999903
import Theorems.hex_16.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999904
import Theorems.hex_f0.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999905
import Theorems.hex_e4.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999906
import Theorems.hex_5e.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999907
import Theorems.hex_9e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999908
import Theorems.hex_a1.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999909
import Theorems.hex_57.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999910
import Theorems.hex_bd.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999911
import Theorems.hex_53.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999912
import Theorems.hex_9d.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999913
import Theorems.hex_c1.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999914
import Theorems.hex_b2.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999915
import Theorems.hex_8a.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999916
import Theorems.hex_cd.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999917
import Theorems.hex_09.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999918
import Theorems.hex_ea.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999919
import Theorems.hex_29.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999920
import Theorems.hex_00.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999921
import Theorems.hex_ee.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999922
import Theorems.hex_8e.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999923
import Theorems.hex_80.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36_b52999924

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999900 <= b) (hhi : b < 52999925) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999901
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999900 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999902
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999901 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999903
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999902 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999904
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999903 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999905
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999904 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999906
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999905 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999907
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999906 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999908
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999907 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999909
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999908 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999910
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999909 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999911
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999910 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999912
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999911 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999913
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999912 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999914
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999913 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999915
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999914 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999916
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999915 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999917
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999916 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999918
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999917 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999919
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999918 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999920
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999919 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999921
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999920 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999922
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999921 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999923
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999922 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999924
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999923 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999924 b hb (by omega) (by omega)
