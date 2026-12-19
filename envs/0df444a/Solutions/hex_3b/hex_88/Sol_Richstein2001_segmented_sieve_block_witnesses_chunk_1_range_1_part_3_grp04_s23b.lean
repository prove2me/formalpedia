-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s23b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T21:53:36.769762+00:00
-- url     : https://prove2.me/submissions/09b51af5-9bf5-4af9-a2fa-159cb0d834e1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_2a.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0551b
import Theorems.hex_bf.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0552b
import Theorems.hex_f0.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0553b
import Theorems.hex_74.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0554b
import Theorems.hex_48.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0555b
import Theorems.hex_d9.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0556b
import Theorems.hex_5d.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0557b
import Theorems.hex_9a.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0558b
import Theorems.hex_e6.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0559b
import Theorems.hex_2c.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0560b
import Theorems.hex_34.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0561b
import Theorems.hex_4c.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0562b
import Theorems.hex_6c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0563b
import Theorems.hex_54.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0564b
import Theorems.hex_f1.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0565b
import Theorems.hex_41.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0566b
import Theorems.hex_c6.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0567b
import Theorems.hex_3b.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0568b
import Theorems.hex_9b.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0569b
import Theorems.hex_38.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0570b
import Theorems.hex_2b.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0571b
import Theorems.hex_ca.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0572b
import Theorems.hex_cd.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0573b
import Theorems.hex_06.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0574b
import Theorems.hex_6d.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0575b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52131000 <= b) (hhi : b < 52131500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52131020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0551b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52131040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0552b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52131060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0553b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52131080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0554b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52131100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0555b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52131120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0556b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52131140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0557b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52131160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0558b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52131180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0559b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52131200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0560b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52131220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0561b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52131240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0562b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52131260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0563b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52131280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0564b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52131300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0565b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52131320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0566b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52131340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0567b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52131360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0568b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52131380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0569b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52131400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0570b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52131420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0571b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52131440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0572b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52131460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0573b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52131480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0574b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0575b b hb (by omega) (by omega)
