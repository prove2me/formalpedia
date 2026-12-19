-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s36b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T06:56:37.91371+00:00
-- url     : https://prove2.me/submissions/e207d319-fbc7-47eb-98a3-df0ca8ce0407

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_1f.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0876b
import Theorems.hex_4b.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0877b
import Theorems.hex_85.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0878b
import Theorems.hex_0a.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0879b
import Theorems.hex_c3.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0880b
import Theorems.hex_a5.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0881b
import Theorems.hex_c4.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0882b
import Theorems.hex_9a.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0883b
import Theorems.hex_41.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0884b
import Theorems.hex_ad.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0885b
import Theorems.hex_eb.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0886b
import Theorems.hex_5a.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0887b
import Theorems.hex_c2.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0888b
import Theorems.hex_98.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0889b
import Theorems.hex_9c.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0890b
import Theorems.hex_64.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0891b
import Theorems.hex_0c.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0892b
import Theorems.hex_26.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0893b
import Theorems.hex_3a.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0894b
import Theorems.hex_b0.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0895b
import Theorems.hex_dc.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0896b
import Theorems.hex_30.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0897b
import Theorems.hex_ee.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0898b
import Theorems.hex_fd.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0899b
import Theorems.hex_4a.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0900b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52177500 <= b) (hhi : b < 52178000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52177520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0876b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52177540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0877b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52177560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0878b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52177580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0879b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52177600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0880b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52177620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0881b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52177640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0882b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52177660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0883b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52177680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0884b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52177700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0885b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52177720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0886b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52177740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0887b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52177760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0888b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52177780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0889b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52177800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0890b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52177820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0891b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52177840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0892b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52177860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0893b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52177880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0894b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52177900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0895b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52177920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0896b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52177940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0897b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52177960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0898b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52177980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0899b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0900b b hb (by omega) (by omega)
