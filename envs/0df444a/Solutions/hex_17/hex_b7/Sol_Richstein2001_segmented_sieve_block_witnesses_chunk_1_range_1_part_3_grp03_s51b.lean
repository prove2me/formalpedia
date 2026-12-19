-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s51b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T12:38:26.272953+00:00
-- url     : https://prove2.me/submissions/9ba3e428-def3-440a-a087-f21903af8c40

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_77.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1251
import Theorems.hex_1d.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1252
import Theorems.hex_3c.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1253
import Theorems.hex_87.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1254
import Theorems.hex_1a.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1255
import Theorems.hex_f5.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1256
import Theorems.hex_47.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1257
import Theorems.hex_9c.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1258
import Theorems.hex_2f.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1259
import Theorems.hex_a8.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1260
import Theorems.hex_28.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1261
import Theorems.hex_c5.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1262
import Theorems.hex_9c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1263
import Theorems.hex_3c.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1264
import Theorems.hex_10.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1265
import Theorems.hex_08.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1266
import Theorems.hex_9d.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1267
import Theorems.hex_8b.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1268
import Theorems.hex_7a.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1269
import Theorems.hex_20.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1270
import Theorems.hex_dd.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1271
import Theorems.hex_42.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1272
import Theorems.hex_60.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1273
import Theorems.hex_8a.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1274
import Theorems.hex_42.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1275

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52105000 <= b) (hhi : b < 52105500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52105020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1251 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52105040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1252 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52105060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1253 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52105080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1254 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52105100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1255 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52105120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1256 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52105140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1257 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52105160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1258 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52105180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1259 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52105200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1260 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52105220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1261 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52105240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1262 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52105260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1263 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52105280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1264 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52105300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1265 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52105320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1266 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52105340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1267 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52105360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1268 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52105380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1269 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52105400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1270 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52105420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1271 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52105440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1272 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52105460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1273 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52105480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1274 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k1275 b hb (by omega) (by omega)
