-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_s30
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:24:53.247869+00:00
-- url     : https://prove2.me/submissions/ec192445-983e-40f6-87e3-4c46877942ce

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d6.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1451
import Theorems.hex_b0.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1452
import Theorems.hex_47.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1453
import Theorems.hex_be.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1454
import Theorems.hex_a3.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1455
import Theorems.hex_06.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1456
import Theorems.hex_87.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1457
import Theorems.hex_8e.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1458
import Theorems.hex_dd.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1459
import Theorems.hex_bf.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1460
import Theorems.hex_b8.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1461
import Theorems.hex_c0.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1462
import Theorems.hex_29.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1463
import Theorems.hex_a2.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1464
import Theorems.hex_c9.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1465
import Theorems.hex_3a.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1466
import Theorems.hex_0b.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1467
import Theorems.hex_3b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1468
import Theorems.hex_fe.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1469
import Theorems.hex_f8.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1470
import Theorems.hex_43.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1471
import Theorems.hex_6a.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1472
import Theorems.hex_ce.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1473
import Theorems.hex_91.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1474
import Theorems.hex_dd.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1475
import Theorems.hex_c4.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1476
import Theorems.hex_ab.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1477
import Theorems.hex_3d.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1478
import Theorems.hex_62.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1479
import Theorems.hex_87.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1480
import Theorems.hex_60.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1481
import Theorems.hex_8c.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1482
import Theorems.hex_36.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1483
import Theorems.hex_55.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1484
import Theorems.hex_36.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1485
import Theorems.hex_a9.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1486
import Theorems.hex_88.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1487
import Theorems.hex_20.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1488
import Theorems.hex_7b.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1489
import Theorems.hex_b4.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1490
import Theorems.hex_ee.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1491
import Theorems.hex_2b.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1492
import Theorems.hex_79.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1493
import Theorems.hex_88.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1494
import Theorems.hex_f5.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1495
import Theorems.hex_a9.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1496
import Theorems.hex_e1.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1497
import Theorems.hex_bc.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1498
import Theorems.hex_37.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1499
import Theorems.hex_f7.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50569000 <= b) (hhi : b < 50569500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50569250 : b < 50569250 then
    if h_50569120 : b < 50569120 then
      if h_50569060 : b < 50569060 then
        if h_50569030 : b < 50569030 then
          if h_50569010 : b < 50569010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1451 b hb (by omega) (by omega)
          else
            if h_50569020 : b < 50569020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1453 b hb (by omega) (by omega)
        else
          if h_50569040 : b < 50569040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1454 b hb (by omega) (by omega)
          else
            if h_50569050 : b < 50569050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1456 b hb (by omega) (by omega)
      else
        if h_50569090 : b < 50569090 then
          if h_50569070 : b < 50569070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1457 b hb (by omega) (by omega)
          else
            if h_50569080 : b < 50569080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1459 b hb (by omega) (by omega)
        else
          if h_50569100 : b < 50569100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1460 b hb (by omega) (by omega)
          else
            if h_50569110 : b < 50569110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1462 b hb (by omega) (by omega)
    else
      if h_50569180 : b < 50569180 then
        if h_50569150 : b < 50569150 then
          if h_50569130 : b < 50569130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1463 b hb (by omega) (by omega)
          else
            if h_50569140 : b < 50569140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1465 b hb (by omega) (by omega)
        else
          if h_50569160 : b < 50569160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1466 b hb (by omega) (by omega)
          else
            if h_50569170 : b < 50569170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1468 b hb (by omega) (by omega)
      else
        if h_50569210 : b < 50569210 then
          if h_50569190 : b < 50569190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1469 b hb (by omega) (by omega)
          else
            if h_50569200 : b < 50569200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1471 b hb (by omega) (by omega)
        else
          if h_50569230 : b < 50569230 then
            if h_50569220 : b < 50569220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1473 b hb (by omega) (by omega)
          else
            if h_50569240 : b < 50569240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1475 b hb (by omega) (by omega)
  else
    if h_50569370 : b < 50569370 then
      if h_50569310 : b < 50569310 then
        if h_50569280 : b < 50569280 then
          if h_50569260 : b < 50569260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1476 b hb (by omega) (by omega)
          else
            if h_50569270 : b < 50569270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1478 b hb (by omega) (by omega)
        else
          if h_50569290 : b < 50569290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1479 b hb (by omega) (by omega)
          else
            if h_50569300 : b < 50569300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1481 b hb (by omega) (by omega)
      else
        if h_50569340 : b < 50569340 then
          if h_50569320 : b < 50569320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1482 b hb (by omega) (by omega)
          else
            if h_50569330 : b < 50569330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1484 b hb (by omega) (by omega)
        else
          if h_50569350 : b < 50569350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1485 b hb (by omega) (by omega)
          else
            if h_50569360 : b < 50569360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1487 b hb (by omega) (by omega)
    else
      if h_50569430 : b < 50569430 then
        if h_50569400 : b < 50569400 then
          if h_50569380 : b < 50569380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1488 b hb (by omega) (by omega)
          else
            if h_50569390 : b < 50569390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1490 b hb (by omega) (by omega)
        else
          if h_50569410 : b < 50569410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1491 b hb (by omega) (by omega)
          else
            if h_50569420 : b < 50569420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1493 b hb (by omega) (by omega)
      else
        if h_50569460 : b < 50569460 then
          if h_50569440 : b < 50569440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1494 b hb (by omega) (by omega)
          else
            if h_50569450 : b < 50569450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1496 b hb (by omega) (by omega)
        else
          if h_50569480 : b < 50569480 then
            if h_50569470 : b < 50569470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1498 b hb (by omega) (by omega)
          else
            if h_50569490 : b < 50569490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k1500 b hb (by omega) (by omega)
