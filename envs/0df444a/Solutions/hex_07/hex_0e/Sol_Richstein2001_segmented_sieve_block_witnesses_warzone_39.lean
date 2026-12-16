-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:41:02.850845+00:00
-- url     : https://prove2.me/submissions/f1448083-fc72-4901-a1c5-c2cbd8cd4baf

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_ca.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999975
import Theorems.hex_e0.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999976
import Theorems.hex_8e.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999977
import Theorems.hex_48.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999978
import Theorems.hex_22.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999979
import Theorems.hex_a0.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999980
import Theorems.hex_e3.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999981
import Theorems.hex_c9.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999982
import Theorems.hex_78.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999983
import Theorems.hex_dc.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999984
import Theorems.hex_cf.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999985
import Theorems.hex_e7.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999986
import Theorems.hex_57.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999987
import Theorems.hex_72.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999988
import Theorems.hex_07.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999989
import Theorems.hex_f3.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999990
import Theorems.hex_02.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999991
import Theorems.hex_e2.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999992
import Theorems.hex_f5.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999993
import Theorems.hex_c8.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999994
import Theorems.hex_e2.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999995
import Theorems.hex_b4.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999996
import Theorems.hex_27.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999997
import Theorems.hex_6e.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999998
import Theorems.hex_f6.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39_b52999999

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999975 <= b) (hhi : b < 53000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999976
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999975 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999977
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999976 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999978
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999977 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999979
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999978 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999980
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999979 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999981
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999980 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999982
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999981 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999983
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999982 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999984
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999983 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999985
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999984 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999986
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999985 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999987
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999986 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999988
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999987 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999989
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999988 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999990
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999989 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999991
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999990 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999992
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999991 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999993
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999992 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999994
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999993 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999995
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999994 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999996
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999995 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999997
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999996 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999998
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999997 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999999
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999998 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999999 b hb (by omega) (by omega)
