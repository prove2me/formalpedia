-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:53:25.379225+00:00
-- url     : https://prove2.me/submissions/97133678-de08-47a7-a86d-e797374cb545

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_38.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1501
import Theorems.hex_d1.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1502
import Theorems.hex_5a.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1503
import Theorems.hex_91.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1504
import Theorems.hex_5f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1505
import Theorems.hex_c9.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1506
import Theorems.hex_d9.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1507
import Theorems.hex_47.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1508
import Theorems.hex_c7.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1509
import Theorems.hex_34.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1510
import Theorems.hex_b6.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1511
import Theorems.hex_88.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1512
import Theorems.hex_12.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1513
import Theorems.hex_85.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1514
import Theorems.hex_95.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1515
import Theorems.hex_ca.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1516
import Theorems.hex_24.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1517
import Theorems.hex_82.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1518
import Theorems.hex_48.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1519
import Theorems.hex_b5.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1520
import Theorems.hex_40.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1521
import Theorems.hex_26.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1522
import Theorems.hex_14.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1523
import Theorems.hex_0e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1524
import Theorems.hex_88.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1525
import Theorems.hex_f1.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1526
import Theorems.hex_f0.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1527
import Theorems.hex_ab.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1528
import Theorems.hex_ae.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1529
import Theorems.hex_a7.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1530
import Theorems.hex_72.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1531
import Theorems.hex_d7.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1532
import Theorems.hex_60.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1533
import Theorems.hex_a7.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1534
import Theorems.hex_e1.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1535
import Theorems.hex_42.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1536
import Theorems.hex_7c.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1537
import Theorems.hex_e5.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1538
import Theorems.hex_74.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1539
import Theorems.hex_87.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1540
import Theorems.hex_ef.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1541
import Theorems.hex_8a.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1542
import Theorems.hex_49.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1543
import Theorems.hex_54.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1544
import Theorems.hex_0a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1545
import Theorems.hex_3e.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1546
import Theorems.hex_b2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1547
import Theorems.hex_ec.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1548
import Theorems.hex_95.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1549
import Theorems.hex_1c.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51055000 <= b) (hhi : b < 51055500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51055250 : b < 51055250 then
    if h_51055120 : b < 51055120 then
      if h_51055060 : b < 51055060 then
        if h_51055030 : b < 51055030 then
          if h_51055010 : b < 51055010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1501 b hb (by omega) (by omega)
          else
            if h_51055020 : b < 51055020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1503 b hb (by omega) (by omega)
        else
          if h_51055040 : b < 51055040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1504 b hb (by omega) (by omega)
          else
            if h_51055050 : b < 51055050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1506 b hb (by omega) (by omega)
      else
        if h_51055090 : b < 51055090 then
          if h_51055070 : b < 51055070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1507 b hb (by omega) (by omega)
          else
            if h_51055080 : b < 51055080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1509 b hb (by omega) (by omega)
        else
          if h_51055100 : b < 51055100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1510 b hb (by omega) (by omega)
          else
            if h_51055110 : b < 51055110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1512 b hb (by omega) (by omega)
    else
      if h_51055180 : b < 51055180 then
        if h_51055150 : b < 51055150 then
          if h_51055130 : b < 51055130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1513 b hb (by omega) (by omega)
          else
            if h_51055140 : b < 51055140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1515 b hb (by omega) (by omega)
        else
          if h_51055160 : b < 51055160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1516 b hb (by omega) (by omega)
          else
            if h_51055170 : b < 51055170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1518 b hb (by omega) (by omega)
      else
        if h_51055210 : b < 51055210 then
          if h_51055190 : b < 51055190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1519 b hb (by omega) (by omega)
          else
            if h_51055200 : b < 51055200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1521 b hb (by omega) (by omega)
        else
          if h_51055230 : b < 51055230 then
            if h_51055220 : b < 51055220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1523 b hb (by omega) (by omega)
          else
            if h_51055240 : b < 51055240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1525 b hb (by omega) (by omega)
  else
    if h_51055370 : b < 51055370 then
      if h_51055310 : b < 51055310 then
        if h_51055280 : b < 51055280 then
          if h_51055260 : b < 51055260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1526 b hb (by omega) (by omega)
          else
            if h_51055270 : b < 51055270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1528 b hb (by omega) (by omega)
        else
          if h_51055290 : b < 51055290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1529 b hb (by omega) (by omega)
          else
            if h_51055300 : b < 51055300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1531 b hb (by omega) (by omega)
      else
        if h_51055340 : b < 51055340 then
          if h_51055320 : b < 51055320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1532 b hb (by omega) (by omega)
          else
            if h_51055330 : b < 51055330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1534 b hb (by omega) (by omega)
        else
          if h_51055350 : b < 51055350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1535 b hb (by omega) (by omega)
          else
            if h_51055360 : b < 51055360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1537 b hb (by omega) (by omega)
    else
      if h_51055430 : b < 51055430 then
        if h_51055400 : b < 51055400 then
          if h_51055380 : b < 51055380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1538 b hb (by omega) (by omega)
          else
            if h_51055390 : b < 51055390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1540 b hb (by omega) (by omega)
        else
          if h_51055410 : b < 51055410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1541 b hb (by omega) (by omega)
          else
            if h_51055420 : b < 51055420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1543 b hb (by omega) (by omega)
      else
        if h_51055460 : b < 51055460 then
          if h_51055440 : b < 51055440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1544 b hb (by omega) (by omega)
          else
            if h_51055450 : b < 51055450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1546 b hb (by omega) (by omega)
        else
          if h_51055480 : b < 51055480 then
            if h_51055470 : b < 51055470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1548 b hb (by omega) (by omega)
          else
            if h_51055490 : b < 51055490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1550 b hb (by omega) (by omega)
