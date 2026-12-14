-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s28
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T18:32:47.617725+00:00
-- url     : https://prove2.me/submissions/1adbf5a4-43d7-4987-b8d1-7c7423a33268

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_49.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1351
import Theorems.hex_e9.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1352
import Theorems.hex_47.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1353
import Theorems.hex_33.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1354
import Theorems.hex_52.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1355
import Theorems.hex_4c.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1356
import Theorems.hex_0d.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1357
import Theorems.hex_cd.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1358
import Theorems.hex_f9.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1359
import Theorems.hex_74.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1360
import Theorems.hex_73.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1361
import Theorems.hex_39.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1362
import Theorems.hex_18.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1363
import Theorems.hex_c1.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1364
import Theorems.hex_d4.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1365
import Theorems.hex_66.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1366
import Theorems.hex_b4.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1367
import Theorems.hex_02.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1368
import Theorems.hex_f8.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1369
import Theorems.hex_8d.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1370
import Theorems.hex_60.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1371
import Theorems.hex_42.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1372
import Theorems.hex_f4.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1373
import Theorems.hex_95.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1374
import Theorems.hex_2c.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1375
import Theorems.hex_9d.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1376
import Theorems.hex_89.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1377
import Theorems.hex_11.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1378
import Theorems.hex_e1.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1379
import Theorems.hex_69.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1380
import Theorems.hex_a1.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1381
import Theorems.hex_fa.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1382
import Theorems.hex_0f.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1383
import Theorems.hex_ac.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1384
import Theorems.hex_1d.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1385
import Theorems.hex_8e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1386
import Theorems.hex_84.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1387
import Theorems.hex_de.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1388
import Theorems.hex_f5.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1389
import Theorems.hex_cc.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1390
import Theorems.hex_d1.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1391
import Theorems.hex_47.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1392
import Theorems.hex_5c.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1393
import Theorems.hex_2d.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1394
import Theorems.hex_66.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1395
import Theorems.hex_be.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1396
import Theorems.hex_84.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1397
import Theorems.hex_17.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1398
import Theorems.hex_16.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1399
import Theorems.hex_6b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s28` (blocks [51973500, 51974000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51973500 <= b) (hhi : b < 51974000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51973750 with h24 | h24
  · rcases Nat.lt_or_ge b 51973630 with h12 | h12
    · rcases Nat.lt_or_ge b 51973570 with h6 | h6
      · rcases Nat.lt_or_ge b 51973540 with h3 | h3
        · rcases Nat.lt_or_ge b 51973520 with h1 | h1
          · rcases Nat.lt_or_ge b 51973510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1351 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1352 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51973530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1353 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1354 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973560 with h5 | h5
          · rcases Nat.lt_or_ge b 51973550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1355 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1356 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1357 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51973600 with h9 | h9
        · rcases Nat.lt_or_ge b 51973590 with h8 | h8
          · rcases Nat.lt_or_ge b 51973580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1358 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1359 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1360 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973620 with h11 | h11
          · rcases Nat.lt_or_ge b 51973610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1361 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1362 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1363 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51973690 with h18 | h18
      · rcases Nat.lt_or_ge b 51973660 with h15 | h15
        · rcases Nat.lt_or_ge b 51973650 with h14 | h14
          · rcases Nat.lt_or_ge b 51973640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1364 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1365 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1366 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973680 with h17 | h17
          · rcases Nat.lt_or_ge b 51973670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1367 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1368 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1369 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51973720 with h21 | h21
        · rcases Nat.lt_or_ge b 51973710 with h20 | h20
          · rcases Nat.lt_or_ge b 51973700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1370 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1371 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1372 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973740 with h23 | h23
          · rcases Nat.lt_or_ge b 51973730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1373 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1374 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1375 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51973880 with h37 | h37
    · rcases Nat.lt_or_ge b 51973820 with h31 | h31
      · rcases Nat.lt_or_ge b 51973790 with h28 | h28
        · rcases Nat.lt_or_ge b 51973770 with h26 | h26
          · rcases Nat.lt_or_ge b 51973760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1376 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1377 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51973780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1378 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1379 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973810 with h30 | h30
          · rcases Nat.lt_or_ge b 51973800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1380 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1381 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1382 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51973850 with h34 | h34
        · rcases Nat.lt_or_ge b 51973840 with h33 | h33
          · rcases Nat.lt_or_ge b 51973830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1383 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1384 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1385 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973870 with h36 | h36
          · rcases Nat.lt_or_ge b 51973860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1386 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1387 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1388 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51973940 with h43 | h43
      · rcases Nat.lt_or_ge b 51973910 with h40 | h40
        · rcases Nat.lt_or_ge b 51973900 with h39 | h39
          · rcases Nat.lt_or_ge b 51973890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1389 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1390 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1391 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973930 with h42 | h42
          · rcases Nat.lt_or_ge b 51973920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1392 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1393 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1394 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51973970 with h46 | h46
        · rcases Nat.lt_or_ge b 51973960 with h45 | h45
          · rcases Nat.lt_or_ge b 51973950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1395 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1396 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1397 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51973990 with h48 | h48
          · rcases Nat.lt_or_ge b 51973980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1398 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1399 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1400 b hb (by omega) (by omega)
