-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s55
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T04:47:39.961492+00:00
-- url     : https://prove2.me/submissions/81840fc5-ed6a-4d26-8c22-d2432b198158

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_64.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1351
import Theorems.hex_f0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1352
import Theorems.hex_d8.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1353
import Theorems.hex_8d.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1354
import Theorems.hex_b8.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1355
import Theorems.hex_1c.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1356
import Theorems.hex_e1.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1357
import Theorems.hex_3e.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1358
import Theorems.hex_2d.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1359
import Theorems.hex_f1.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1360
import Theorems.hex_a4.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1361
import Theorems.hex_ab.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1362
import Theorems.hex_f2.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1363
import Theorems.hex_81.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1364
import Theorems.hex_51.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1365
import Theorems.hex_27.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1366
import Theorems.hex_1a.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1367
import Theorems.hex_f6.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1368
import Theorems.hex_59.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1369
import Theorems.hex_c7.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1370
import Theorems.hex_27.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1371
import Theorems.hex_6f.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1372
import Theorems.hex_eb.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1373
import Theorems.hex_97.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1374
import Theorems.hex_24.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1375

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s55` (blocks [52227000, 52227500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52227000 <= b) (hhi : b < 52227500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52227260 with h12 | h12
  · rcases Nat.lt_or_ge b 52227140 with h6 | h6
    · rcases Nat.lt_or_ge b 52227080 with h3 | h3
      · rcases Nat.lt_or_ge b 52227040 with h1 | h1
        · rcases Nat.lt_or_ge b 52227020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1351 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1352 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52227060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1353 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1354 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52227120 with h5 | h5
        · rcases Nat.lt_or_ge b 52227100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1355 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1356 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1357 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52227200 with h9 | h9
      · rcases Nat.lt_or_ge b 52227180 with h8 | h8
        · rcases Nat.lt_or_ge b 52227160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1358 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1359 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1360 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52227240 with h11 | h11
        · rcases Nat.lt_or_ge b 52227220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1361 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1362 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1363 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52227380 with h18 | h18
    · rcases Nat.lt_or_ge b 52227320 with h15 | h15
      · rcases Nat.lt_or_ge b 52227300 with h14 | h14
        · rcases Nat.lt_or_ge b 52227280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1364 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1365 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1366 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52227360 with h17 | h17
        · rcases Nat.lt_or_ge b 52227340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1367 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1368 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1369 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52227440 with h21 | h21
      · rcases Nat.lt_or_ge b 52227420 with h20 | h20
        · rcases Nat.lt_or_ge b 52227400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1370 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1371 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1372 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52227480 with h23 | h23
        · rcases Nat.lt_or_ge b 52227460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1373 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1374 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1375 b hb (by omega) (by omega)
