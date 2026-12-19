-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s53
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T16:24:07.660331+00:00
-- url     : https://prove2.me/submissions/07eae0f5-69bd-44e9-b04b-29afe1942ad8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_77.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1301
import Theorems.hex_01.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1302
import Theorems.hex_e9.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1303
import Theorems.hex_ca.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1304
import Theorems.hex_f0.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1305
import Theorems.hex_90.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1306
import Theorems.hex_7b.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1307
import Theorems.hex_07.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1308
import Theorems.hex_45.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1309
import Theorems.hex_fb.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1310
import Theorems.hex_50.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1311
import Theorems.hex_b8.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1312
import Theorems.hex_e5.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1313
import Theorems.hex_37.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1314
import Theorems.hex_4c.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1315
import Theorems.hex_c5.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1316
import Theorems.hex_d3.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1317
import Theorems.hex_3e.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1318
import Theorems.hex_bf.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1319
import Theorems.hex_a6.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1320
import Theorems.hex_db.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1321
import Theorems.hex_b4.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1322
import Theorems.hex_eb.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1323
import Theorems.hex_c2.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1324
import Theorems.hex_c1.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1325

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s53` (blocks [52626000, 52626500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52626000 <= b) (hhi : b < 52626500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52626260 with h12 | h12
  · rcases Nat.lt_or_ge b 52626140 with h6 | h6
    · rcases Nat.lt_or_ge b 52626080 with h3 | h3
      · rcases Nat.lt_or_ge b 52626040 with h1 | h1
        · rcases Nat.lt_or_ge b 52626020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1301 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1302 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52626060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1303 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1304 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52626120 with h5 | h5
        · rcases Nat.lt_or_ge b 52626100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1305 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1306 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1307 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52626200 with h9 | h9
      · rcases Nat.lt_or_ge b 52626180 with h8 | h8
        · rcases Nat.lt_or_ge b 52626160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1308 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1309 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1310 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52626240 with h11 | h11
        · rcases Nat.lt_or_ge b 52626220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1311 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1312 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1313 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52626380 with h18 | h18
    · rcases Nat.lt_or_ge b 52626320 with h15 | h15
      · rcases Nat.lt_or_ge b 52626300 with h14 | h14
        · rcases Nat.lt_or_ge b 52626280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1314 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1315 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1316 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52626360 with h17 | h17
        · rcases Nat.lt_or_ge b 52626340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1317 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1318 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1319 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52626440 with h21 | h21
      · rcases Nat.lt_or_ge b 52626420 with h20 | h20
        · rcases Nat.lt_or_ge b 52626400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1320 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1321 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1322 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52626480 with h23 | h23
        · rcases Nat.lt_or_ge b 52626460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1323 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1324 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1325 b hb (by omega) (by omega)
