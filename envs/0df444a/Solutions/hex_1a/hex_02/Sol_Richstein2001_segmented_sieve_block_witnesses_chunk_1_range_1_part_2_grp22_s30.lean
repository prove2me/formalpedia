-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s30
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T18:06:04.736405+00:00
-- url     : https://prove2.me/submissions/ded1b79b-ae60-430a-87b6-bbcbf8edd428

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fb.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1451
import Theorems.hex_90.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1452
import Theorems.hex_0f.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1453
import Theorems.hex_25.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1454
import Theorems.hex_02.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1455
import Theorems.hex_ae.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1456
import Theorems.hex_2a.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1457
import Theorems.hex_50.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1458
import Theorems.hex_27.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1459
import Theorems.hex_b4.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1460
import Theorems.hex_ed.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1461
import Theorems.hex_9a.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1462
import Theorems.hex_86.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1463
import Theorems.hex_b7.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1464
import Theorems.hex_0f.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1465
import Theorems.hex_cc.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1466
import Theorems.hex_08.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1467
import Theorems.hex_19.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1468
import Theorems.hex_94.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1469
import Theorems.hex_a2.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1470
import Theorems.hex_4b.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1471
import Theorems.hex_8f.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1472
import Theorems.hex_fd.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1473
import Theorems.hex_97.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1474
import Theorems.hex_06.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1475
import Theorems.hex_59.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1476
import Theorems.hex_cf.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1477
import Theorems.hex_f1.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1478
import Theorems.hex_73.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1479
import Theorems.hex_ef.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1480
import Theorems.hex_55.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1481
import Theorems.hex_7c.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1482
import Theorems.hex_a7.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1483
import Theorems.hex_d2.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1484
import Theorems.hex_d0.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1485
import Theorems.hex_12.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1486
import Theorems.hex_d7.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1487
import Theorems.hex_c6.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1488
import Theorems.hex_7a.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1489
import Theorems.hex_a2.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1490
import Theorems.hex_2b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1491
import Theorems.hex_e9.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1492
import Theorems.hex_da.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1493
import Theorems.hex_0b.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1494
import Theorems.hex_29.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1495
import Theorems.hex_6d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1496
import Theorems.hex_ec.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1497
import Theorems.hex_b4.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1498
import Theorems.hex_ee.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1499
import Theorems.hex_6f.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s30` (blocks [51854500, 51855000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51854500 <= b) (hhi : b < 51855000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51854750 with h24 | h24
  · rcases Nat.lt_or_ge b 51854630 with h12 | h12
    · rcases Nat.lt_or_ge b 51854570 with h6 | h6
      · rcases Nat.lt_or_ge b 51854540 with h3 | h3
        · rcases Nat.lt_or_ge b 51854520 with h1 | h1
          · rcases Nat.lt_or_ge b 51854510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51854530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854560 with h5 | h5
          · rcases Nat.lt_or_ge b 51854550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51854600 with h9 | h9
        · rcases Nat.lt_or_ge b 51854590 with h8 | h8
          · rcases Nat.lt_or_ge b 51854580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854620 with h11 | h11
          · rcases Nat.lt_or_ge b 51854610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51854690 with h18 | h18
      · rcases Nat.lt_or_ge b 51854660 with h15 | h15
        · rcases Nat.lt_or_ge b 51854650 with h14 | h14
          · rcases Nat.lt_or_ge b 51854640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854680 with h17 | h17
          · rcases Nat.lt_or_ge b 51854670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51854720 with h21 | h21
        · rcases Nat.lt_or_ge b 51854710 with h20 | h20
          · rcases Nat.lt_or_ge b 51854700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854740 with h23 | h23
          · rcases Nat.lt_or_ge b 51854730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51854880 with h37 | h37
    · rcases Nat.lt_or_ge b 51854820 with h31 | h31
      · rcases Nat.lt_or_ge b 51854790 with h28 | h28
        · rcases Nat.lt_or_ge b 51854770 with h26 | h26
          · rcases Nat.lt_or_ge b 51854760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51854780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854810 with h30 | h30
          · rcases Nat.lt_or_ge b 51854800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51854850 with h34 | h34
        · rcases Nat.lt_or_ge b 51854840 with h33 | h33
          · rcases Nat.lt_or_ge b 51854830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854870 with h36 | h36
          · rcases Nat.lt_or_ge b 51854860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51854940 with h43 | h43
      · rcases Nat.lt_or_ge b 51854910 with h40 | h40
        · rcases Nat.lt_or_ge b 51854900 with h39 | h39
          · rcases Nat.lt_or_ge b 51854890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854930 with h42 | h42
          · rcases Nat.lt_or_ge b 51854920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51854970 with h46 | h46
        · rcases Nat.lt_or_ge b 51854960 with h45 | h45
          · rcases Nat.lt_or_ge b 51854950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51854990 with h48 | h48
          · rcases Nat.lt_or_ge b 51854980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k1500 b hb (by omega) (by omega)
